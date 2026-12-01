import LeanDb.Native

/-! An opaque principal for the `view%` v2 tests, declared in its own module (as a publication
layer declares its `Subject`): storage, scalar query evidence and a native text column, and
deliberately no `Wire`, so it can be filtered on (`principal := owner`) but never projected. -/

namespace TestsModel.ViewsV2

structure Subject where
  private mk ::
  digest : String
  deriving BEq, Repr

/-- Runtime-only construction (the gateway's job in an application). -/
def Subject.ofDigest (digest : String) : Subject := ⟨digest⟩

instance : LeanDb.Model.StorageCodec Subject :=
  ⟨Ontology.Codec.string.checked (fun digest => pure ⟨digest⟩) Subject.digest⟩

instance : LeanDb.Model.FieldType Subject := ⟨.scalar, ⟨.none, false⟩⟩

instance : LeanDb.Model.SqlScalar Subject := ⟨.text, fun subject => .ok (some (.text subject.digest)), false⟩

instance : LeanDb.ColCodec Subject := LeanDb.Native.textCodec (fun digest => pure ⟨digest⟩) Subject.digest

end TestsModel.ViewsV2
