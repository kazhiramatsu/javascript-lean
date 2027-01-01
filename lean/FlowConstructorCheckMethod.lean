import FlowConstructorCheckFile
import Test262MethodConstructors

/-!
Preserve the edition-specific method table and the restricted reader
used by the 2026 constructor extension. The profile's Pass is the
generic source contract specialized to this table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.MethodConstructorComposition
open MethodConstructors

abbrev Pass := ConstructorCheck.Pass library

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ MethodConstructors.Pass strict effective :=
  ConstructorCheck.pass_iff

theorem check_iff {p : MethodConstructors.Program} :
    check p = true ↔ ConstructorCheck.File library p := ConstructorCheck.check_iff

theorem pass {src header body : String} {ts : Tokens} {p : MethodConstructors.Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ConstructorCheck.pass library joined comment lex (read parsed).1 (read parsed).2 accepted strict

end JsProof.Test262.MethodConstructorComposition
