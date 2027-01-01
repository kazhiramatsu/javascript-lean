import FlowTemporalPropertyMethod
import Test262AtomicsMetadata

/-!
The atomics method table supplies its own signatures. Verify the name
and arity conditions once for all scripts in this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AtomicsMetadataComposition
open TemporalPropertyComposition (valid)
variable {p : AtomicsMetadata.Program} {strict : Bool}

theorem table_valid : valid AtomicsMetadata.table = true := by rfl

def File := MethodMetadataComposition.File AtomicsMetadata.table

theorem check_iff : AtomicsMetadata.check p = true ↔ File p :=
  MethodMetadataComposition.check_iff

theorem file_iff : File p ↔ MethodMetadata.Verified strict AtomicsMetadata.table p :=
  MethodMetadataComposition.file_iff table_valid

def Pass := MethodMetadataComposition.Pass AtomicsMetadata.table

theorem pass_iff {effective : String} : Pass strict effective ↔ AtomicsMetadata.Pass strict effective :=
  MethodMetadataComposition.pass_iff table_valid

theorem pass {src header body : String} {ts : AtomicsMetadata.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AtomicsMetadata.lexAll body = .ok ts) (parsed : AtomicsMetadata.parse ts = some p)
    (ok : AtomicsMetadata.check p = true) (strict : Bool) : Pass strict (script strict src) :=
  MethodMetadataComposition.pass bind comment tokens parsed ok strict

end JsProof.Test262.AtomicsMetadataComposition
