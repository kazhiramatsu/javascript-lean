import FlowTemporalPropertyMethod
import Test262ResourceMetadata

/-!
The resource method table supplies its own signatures. Verify the name
and arity conditions once for all scripts in this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceMetadataComposition
open TemporalPropertyComposition (valid)
variable {p : ResourceMetadata.Program} {strict : Bool}

theorem table_valid : valid ResourceMetadata.table = true := by rfl

def File := MethodMetadataComposition.File ResourceMetadata.table

theorem check_iff : ResourceMetadata.check p = true ↔ File p :=
  MethodMetadataComposition.check_iff

theorem file_iff : File p ↔ MethodMetadata.Verified strict ResourceMetadata.table p :=
  MethodMetadataComposition.file_iff table_valid

def Pass := MethodMetadataComposition.Pass ResourceMetadata.table

theorem pass_iff {effective : String} : Pass strict effective ↔ ResourceMetadata.Pass strict effective :=
  MethodMetadataComposition.pass_iff table_valid

theorem pass {src header body : String} {ts : ResourceMetadata.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : ResourceMetadata.lexAll body = .ok ts) (parsed : ResourceMetadata.parse ts = some p)
    (ok : ResourceMetadata.check p = true) (strict : Bool) : Pass strict (script strict src) :=
  MethodMetadataComposition.pass bind comment tokens parsed ok strict

end JsProof.Test262.ResourceMetadataComposition
