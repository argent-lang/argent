//! Raw active layout access for the shell validator.

use crate::compiler::syntax::FieldDecl;

use super::{
    AppCompilationContext, CompiledActorId, ContractStateLayout, LayoutField, PhysicalFieldId, Result, SourceFieldId, SourceStateId,
    SourceStorageRelation, StorageFieldId, StoragePhysicalField, StoragePhysicalRelation, TypeRef, packed_layout_field_len,
};

impl LayoutField {
    pub(crate) fn packed_len(&self) -> usize {
        self.packed_len
    }
}

impl StorageFieldId {
    pub(crate) fn state(&self) -> &SourceStateId {
        &self.state.0
    }
}

impl ContractStateLayout {
    pub(crate) fn shell_actor(&self) -> &CompiledActorId {
        &self.actor
    }

    pub(crate) fn shell_state(&self) -> &SourceStateId {
        &self.source.id
    }

    pub(crate) fn shell_storage(&self) -> &SourceStateId {
        &self.storage.id.0
    }

    pub(crate) fn source_fields(&self) -> &[(SourceFieldId, TypeRef)] {
        &self.source.fields
    }

    pub(crate) fn storage_fields(&self) -> &[(StorageFieldId, TypeRef, usize)] {
        &self.storage.fields
    }

    pub(crate) fn source_to_storage(&self) -> &SourceStorageRelation {
        &self.source_to_storage
    }

    pub(crate) fn storage_to_physical(&self) -> &StoragePhysicalRelation {
        &self.storage_to_physical
    }
}

impl StoragePhysicalRelation {
    pub(crate) fn storage_pairs(&self) -> &[StoragePhysicalField] {
        match self {
            Self::Identity { storage_to_physical } | Self::Augmented { storage_to_physical, .. } => storage_to_physical,
        }
    }
}

impl StoragePhysicalField {
    pub(crate) fn storage(&self) -> &StorageFieldId {
        &self.storage
    }

    pub(crate) fn physical(&self) -> &PhysicalFieldId {
        &self.physical
    }
}

impl AppCompilationContext<'_> {
    pub(crate) fn shell_packed_width(&self, owner: &SourceStateId, index: usize, field: &FieldDecl) -> Result<usize> {
        packed_layout_field_len(&field.ty, owner, index, &field.name, self)
    }
}
