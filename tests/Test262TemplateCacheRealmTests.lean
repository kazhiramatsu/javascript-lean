import Test262TemplateCacheRealm
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TemplateCacheRealm.Tests


open GeneratorMeta (ascii)
def accepts (s : String) : Bool :=
  match lex s with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false



def fixture (src : String) (relation := "notSameValue") (target := "other.eval") :=
  "var other=$262.createRealm().global;var strings1,strings2;" ++
  "strings1=(function(strings){return strings;})`x`;strings2=" ++ target ++ "('" ++
  src ++ "');assert." ++ relation ++ "(strings1,strings2);"

def tag := "(function(strings){return strings;})`x`"

theorem disjoint : accepts (fixture tag) = true := by kernel_rfl
theorem repeated : accepts (fixture tag "sameValue") = false := by kernel_rfl

theorem wrongRealm : accepts (fixture tag "notSameValue" "eval") = false := by kernel_rfl
theorem trailing : accepts (fixture (tag ++ ";other")) = false := by kernel_rfl
theorem alteredTag : accepts (fixture "(function(strings){return null;})`x`") = false := by kernel_rfl
theorem substitution : accepts (fixture "(function(strings){return strings;})`x${1}`") = false := by kernel_rfl


end JsProof.Test262.TemplateCacheRealm.Tests

#print axioms JsProof.Test262.TemplateCacheRealm.CallResult
#print axioms JsProof.Test262.TemplateCacheRealm.home
#print axioms JsProof.Test262.TemplateCacheRealm.away
#print axioms JsProof.Test262.TemplateCacheRealm.intrinsics
#print axioms JsProof.Test262.TemplateCacheRealm.evalFn
#print axioms JsProof.Test262.TemplateCacheRealm.foreignGlobal
#print axioms JsProof.Test262.TemplateCacheRealm.created
#print axioms JsProof.Test262.TemplateCacheRealm.disjoint
#print axioms JsProof.Test262.TemplateCacheRealm.first
#print axioms JsProof.Test262.TemplateCacheRealm.ready
#print axioms JsProof.Test262.TemplateCacheRealm.proto
#print axioms JsProof.Test262.TemplateCacheRealm.tagFn
#print axioms JsProof.Test262.TemplateCacheRealm.enter
#print axioms JsProof.Test262.TemplateCacheRealm.untouched
#print axioms JsProof.Test262.TemplateCacheRealm.entering
#print axioms JsProof.Test262.TemplateCacheRealm.cross
#print axioms JsProof.Test262.TemplateCacheRealm.Program
#print axioms JsProof.Test262.TemplateCacheRealm.lex
#print axioms JsProof.Test262.TemplateCacheRealm.Read.tag
#print axioms JsProof.Test262.TemplateCacheRealm.Read.script
#print axioms JsProof.Test262.TemplateCacheRealm.code
#print axioms JsProof.Test262.TemplateCacheRealm.nilEnv
#print axioms JsProof.Test262.TemplateCacheRealm.returned
#print axioms JsProof.Test262.TemplateCacheRealm.returned_template
#print axioms JsProof.Test262.TemplateCacheRealm.engine
#print axioms JsProof.Test262.TemplateCacheRealm.input
#print axioms JsProof.Test262.TemplateCacheRealm.disabled
#print axioms JsProof.Test262.TemplateCacheRealm.evaluated
#print axioms JsProof.Test262.TemplateCacheRealm.declared
#print axioms JsProof.Test262.TemplateCacheRealm.setup
#print axioms JsProof.Test262.TemplateCacheRealm.Routing
#print axioms JsProof.Test262.TemplateCacheRealm.setup_iff
#print axioms JsProof.Test262.TemplateCacheRealm.imported
#print axioms JsProof.Test262.TemplateCacheRealm.test
#print axioms JsProof.Test262.TemplateCacheRealm.Observed
#print axioms JsProof.Test262.TemplateCacheRealm.test_iff
#print axioms JsProof.Test262.TemplateCacheRealm.execute
#print axioms JsProof.Test262.TemplateCacheRealm.Flow
#print axioms JsProof.Test262.TemplateCacheRealm.execute_iff
#print axioms JsProof.Test262.TemplateCacheRealm.Inherits
#print axioms JsProof.Test262.TemplateCacheRealm.protos
#print axioms JsProof.Test262.TemplateCacheRealm.Verified
#print axioms JsProof.Test262.TemplateCacheRealm.Flow.verified
#print axioms JsProof.Test262.TemplateCacheRealm.Effects
#print axioms JsProof.Test262.TemplateCacheRealm.check
#print axioms JsProof.Test262.TemplateCacheRealm.check_iff
#print axioms JsProof.Test262.TemplateCacheRealm.parse
#print axioms JsProof.Test262.TemplateCacheRealm.parse_iff
#print axioms JsProof.Test262.TemplateCacheRealm.Pass
#print axioms JsProof.Test262.TemplateCacheRealm.pass_both
#print axioms JsProof.Test262.TemplateCacheRealm.replay
#print axioms JsProof.Test262.TemplateCacheRealm.Tests.disjoint
#print axioms JsProof.Test262.TemplateCacheRealm.Tests.repeated
#print axioms JsProof.Test262.TemplateCacheRealm.Tests.wrongRealm
#print axioms JsProof.Test262.TemplateCacheRealm.Tests.trailing
#print axioms JsProof.Test262.TemplateCacheRealm.Tests.alteredTag
#print axioms JsProof.Test262.TemplateCacheRealm.Tests.substitution
