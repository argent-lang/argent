import LineageSpec

namespace InputOpening

open Lineage

/-- Read the state hole of the script actually presented in this spend. -/
def payload (p : Plan) (a : Actor) (script : Bytes) : Bytes :=
  (script.drop (p.frame a).pre.length).take (p.width a)

/-- The VM has opened the spent lock and is executing these static bytes.
If decoding the state hole succeeds, the reader reports those fields.
Neither successful decoding nor correct field contents are premises. -/
structure Read (h : Hashes) (p : Plan) (seen : Presented) (coin : Coin)
    (a : Actor) (env : Env) (script : Bytes) : Prop where
  known : a ∈ p.actors
  observed : seen.redeem script
  lock : coin.lockingScript = h.lock script
  size : script.length = (p.frame a).pre.length + p.width a + (p.frame a).post.length
  before : script.take (p.frame a).pre.length = (p.frame a).pre
  after : script.drop ((p.frame a).pre.length + p.width a) = (p.frame a).post
  fields : ∀ actual, p.decode a (payload p a script) = some actual → env.fields = actual
  witnesses : seen.Witnesses env

def Opens (h : Hashes) (p : Plan) (seen : Presented) (coin : Coin) (a : Actor) (env : Env) : Prop :=
  ∃ script, Read h p seen coin a env script

/-- Initialization supplies a successful decode. Compatibility transfers
it across the two interpretations of this script. This is why a reader
does not have to validate the state pushes a second time. -/
def Sound : Prop :=
  ∀ {h p seen coin a env script},
    Binding h p seen → Compatible p → CoinOK h p coin → Read h p seen coin a env script →
    p.decode a (payload p a script) = some env.fields ∧
    Active h p seen coin a env ∧ ContextOK h p a env.fields

end InputOpening
