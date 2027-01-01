import FlowTemporalPropertyMethod
import Test262EditionMetadata

/-!
The edition method table supplies its own signatures. Verify the name
and arity conditions once for all scripts in this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EditionMetadataComposition
open TemporalPropertyComposition (valid)
variable {p : EditionMetadata.Program} {strict : Bool}

theorem table_valid : valid EditionMetadata.table = true := by rfl

def File := MethodMetadataComposition.File EditionMetadata.table

theorem check_iff : EditionMetadata.check p = true ↔ File p :=
  MethodMetadataComposition.check_iff

theorem file_iff : File p ↔ MethodMetadata.Verified strict EditionMetadata.table p :=
  MethodMetadataComposition.file_iff table_valid

def Pass := MethodMetadataComposition.Pass EditionMetadata.table

theorem pass_iff {effective : String} : Pass strict effective ↔ EditionMetadata.Pass strict effective :=
  MethodMetadataComposition.pass_iff table_valid

theorem pass {src header body : String} {ts : EditionMetadata.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : EditionMetadata.lexAll body = .ok ts) (parsed : EditionMetadata.parse ts = some p)
    (ok : EditionMetadata.check p = true) (strict : Bool) : Pass strict (script strict src) :=
  MethodMetadataComposition.pass bind comment tokens parsed ok strict

end JsProof.Test262.EditionMetadataComposition
