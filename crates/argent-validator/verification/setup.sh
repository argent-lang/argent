#!/usr/bin/env bash
# Install the pinned Aeneas verification tools in a local cache.
#
# ISC License
#
# Copyright (c) 2022-2024 Kaspa developers
#
# Permission to use, copy, modify, and distribute this software for any
# purpose with or without fee is hereby granted, provided that the above
# copyright notice and this permission notice appear in all copies.
#
# THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES
# WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF
# MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR
# ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES
# WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN
# ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF
# OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
set -euo pipefail

die() { printf '%s\n' "$*" >&2; exit 1; }

[[ $(uname -s) == Linux ]] || die "Aeneas setup requires Linux."
arch=$(uname -m)
case $arch in
    x86_64)
        lean_platform=linux
        aeneas_sha256=cbbae7f09a6f5d4c32faf0f6a6ab62ab0b249f576a09bab44f4c0368f964b2dc
        lean_sha256=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb
        ;;
    aarch64)
        lean_platform=linux_aarch64
        aeneas_sha256=84902d8e688ea2325ddb6c20e591610ecaee6b419b6439fc205c36077bc3515c
        lean_sha256=35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726
        ;;
    *) die "Aeneas setup supports x86_64 and aarch64, not $arch." ;;
esac

aeneas_tag=nightly-2026.12.23-6aaefc2
lean_version=4.36.0
rust_channel=nightly-2026-11-25
cache=${AENEAS_HOME:-${XDG_CACHE_HOME:-$HOME/.cache}/argent/aeneas-6aaefc2}
mkdir -p -- "$cache/archives"
cache=$(realpath -- "$cache")
export PATH="${CARGO_HOME:-$HOME/.cargo}/bin:$PATH"
for tool in curl flock git python3 rustup sha256sum tar zstd; do
    command -v "$tool" >/dev/null || die "Aeneas setup requires $tool."
done

exec 9>"$cache/.setup.lock"
flock -w 30 9 || die "Another Aeneas setup is using $cache."
tmp=$(mktemp -d "$cache/.setup.XXXXXX")
trap 'rm -rf -- "$tmp"' EXIT

check_archive() {
    local sum
    sum=$(sha256sum < "$2")
    [[ ${sum%% *} == "$1" ]] || die "SHA-256 mismatch for $2."
}

cache_release() {
    local url=$1 checksum=$2 archive
    archive="$cache/archives/${url##*/}"
    if [[ ! -f $archive ]]; then
        curl --fail --silent --show-error --location --retry 2 --output "$tmp/download" "$url"
        check_archive "$checksum" "$tmp/download"
        mv -- "$tmp/download" "$archive"
    else
        check_archive "$checksum" "$archive"
    fi
}

unpack_release() {
    cache_release "$1" "$2"
    tar --extract --file "$cache/archives/${1##*/}" --directory "$3" --no-same-owner
}

lean_dir="lean-$lean_version-$lean_platform"
if [[ ! -e $cache/bin ]]; then
    mkdir -- "$tmp/bin"
    unpack_release "https://github.com/AeneasVerif/aeneas/releases/download/$aeneas_tag/aeneas-linux-$arch.tar.gz" \
        "$aeneas_sha256" "$tmp/bin"
    mv -T -- "$tmp/bin" "$cache/bin"
fi
if [[ ! -e $cache/$lean_dir ]]; then
    unpack_release "https://github.com/leanprover/lean4/releases/download/v$lean_version/$lean_dir.tar.zst" \
        "$lean_sha256" "$tmp"
    mv -T -- "$tmp/$lean_dir" "$cache/$lean_dir"
fi

backend="$cache/bin/backends/lean"
[[ -x $cache/bin/charon && -x $cache/bin/charon-driver && -f $backend/.lake/build/lib/lean/Aeneas.olean ]] ||
    die "Incomplete Aeneas bundle in $cache/bin."
[[ $("$cache/bin/aeneas" -version) == "aeneas $aeneas_tag" ]] || die "Wrong Aeneas version in $cache/bin."
[[ $("$cache/$lean_dir/bin/lean" --version) == "Lean (version $lean_version,"* ]] ||
    die "Wrong Lean version in $cache/$lean_dir."

export RUSTUP_HOME="$cache/rustup" MATHLIB_CACHE_DIR="$cache/math-cache" GIT_TERMINAL_PROMPT=0
export PATH="$cache/$lean_dir/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
installed=$(rustup component list --toolchain "$rust_channel" --installed 2>/dev/null || true)
if ! grep -qxF "rustc-dev-${arch}-unknown-linux-gnu" <<< "$installed" ||
   ! grep -qxF "llvm-tools-${arch}-unknown-linux-gnu" <<< "$installed" ||
   ! grep -qxF rust-std-x86_64-unknown-linux-gnu <<< "$installed" ||
   ! grep -qxF rust-src <<< "$installed"; then
    # Rust compiler tools run natively. Charon uses the same target on both hosts.
    rustup toolchain install "$rust_channel" --profile minimal --component rustc-dev,llvm-tools,rust-src \
        --target x86_64-unknown-linux-gnu --no-self-update
fi

cd -- "$backend"
mkdir -p -- .lake/packages
python3 - <<'PY' > "$tmp/packages"
import json
from pathlib import Path

for package in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    print(package["name"], package["url"], package["rev"], sep="\t")
PY
while IFS=$'\t' read -r name url rev; do
    dest=".lake/packages/$name"
    if [[ -e $dest ]]; then
        [[ $(git -C "$dest" rev-parse --show-toplevel) == "$backend/$dest" &&
           $(git -C "$dest" rev-parse HEAD) == "$rev" ]] || die "Unexpected checkout at $backend/$dest."
        continue
    fi
    git init --quiet "$tmp/$name"
    git -C "$tmp/$name" remote add origin "$url"
    git -C "$tmp/$name" -c credential.helper= fetch --quiet --no-tags --depth 1 origin "$rev"
    git -C "$tmp/$name" checkout --quiet --detach FETCH_HEAD
    mv -T -- "$tmp/$name" "$dest"
done < "$tmp/packages"

printf 'import Aeneas\n' > "$tmp/Check.lean"
if ! lake env lean "$tmp/Check.lean" >/dev/null 2>&1; then
    find Aeneas* -type f -name '*.lean' -exec awk '
        /^[[:space:]]*((public|meta)[[:space:]]+)*import[[:space:]]/ {
            for (i = 1; i < NF; ++i) if ($i == "import") {
                if ($(i + 1) ~ /^(Mathlib|Batteries|Qq|Aesop)(\.|$)/) print $(i + 1)
                break
            }
        }
    ' {} + | sort -u > "$tmp/modules"
    mapfile -t modules < "$tmp/modules"
    (( ${#modules[@]} )) || die "No cacheable imports found in $backend."
    lake exe cache get "${modules[@]}"
fi
lake env printenv LEAN_PATH > "$tmp/leanpath"
LEAN_PATH=$(<"$tmp/leanpath") lean "$tmp/Check.lean"
mv -T -- "$tmp/leanpath" "$cache/leanpath"
printf 'Aeneas setup ready in %s\n' "$cache"
