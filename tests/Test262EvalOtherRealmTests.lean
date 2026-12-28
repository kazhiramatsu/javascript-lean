import Test262EvalOtherRealm
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.EvalOtherRealm.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false

def caller (code subject ans : String) :=
  "var other=$262.createRealm().global;var otherEval=other.eval;otherEval('"
  ++ code ++ "');assert.sameValue(typeof foo,'undefined');assert.sameValue(other."
  ++ subject ++ "," ++ ans ++ ");"

theorem importedAlias :
    accepts (caller "var foo=41;" "foo" "41") = true := by kernel_rfl

theorem crossedName :
    accepts (caller "var foo=41;" "x" "41") = false := by kernel_rfl

theorem strictString :
    accepts (caller "\"use strict\"; var foo=41;" "foo" "41") = false := by kernel_rfl

theorem ignoredStatement :
    accepts (caller "var foo=41; foo=42;" "foo" "41") = false := by kernel_rfl

theorem wrongReply :
    accepts (caller "var foo=41;" "foo" "40") = false := by kernel_rfl

theorem badGlobals :
    accepts ("var other=$262.createRealm().global;var otherEval=eval;"
      ++ "otherEval('var foo=21;');assert.sameValue(typeof foo,'undefined');"
      ++ "assert.sameValue(other.foo,21);") = false := by kernel_rfl

theorem deniedReference :
    dispatch otherRef [] true initial = none := by kernel_rfl


end JsProof.Test262.EvalOtherRealm.Tests

#print axioms JsProof.Test262.EvalOtherRealm.Realm
#print axioms JsProof.Test262.EvalOtherRealm.Realms
#print axioms JsProof.Test262.EvalOtherRealm.Realms.atRealm
#print axioms JsProof.Test262.EvalOtherRealm.Realms.write
#print axioms JsProof.Test262.EvalOtherRealm.read_after
#print axioms JsProof.Test262.EvalOtherRealm.isolated
#print axioms JsProof.Test262.EvalOtherRealm.evalObject
#print axioms JsProof.Test262.EvalOtherRealm.evalId
#print axioms JsProof.Test262.EvalOtherRealm.otherRef
#print axioms JsProof.Test262.EvalOtherRealm.otherEvalRef
#print axioms JsProof.Test262.EvalOtherRealm.fresh
#print axioms JsProof.Test262.EvalOtherRealm.reference
#print axioms JsProof.Test262.EvalOtherRealm.fresh_pair
#print axioms JsProof.Test262.EvalOtherRealm.callerFrame
#print axioms JsProof.Test262.EvalOtherRealm.entry
#print axioms JsProof.Test262.EvalOtherRealm.initial
#print axioms JsProof.Test262.EvalOtherRealm.launch
#print axioms JsProof.Test262.EvalOtherRealm.imported
#print axioms JsProof.Test262.EvalOtherRealm.dispatch
#print axioms JsProof.Test262.EvalOtherRealm.Called
#print axioms JsProof.Test262.EvalOtherRealm.dispatch_iff
#print axioms JsProof.Test262.EvalOtherRealm.Called.preserves
#print axioms JsProof.Test262.EvalOtherRealm.programBody
#print axioms JsProof.Test262.EvalOtherRealm.invoke
#print axioms JsProof.Test262.EvalOtherRealm.route
#print axioms JsProof.Test262.EvalOtherRealm.no_leak
#print axioms JsProof.Test262.EvalOtherRealm.lex
#print axioms JsProof.Test262.EvalOtherRealm.Program
#print axioms JsProof.Test262.EvalOtherRealm.Read.binding
#print axioms JsProof.Test262.EvalOtherRealm.Read.binding_iff
#print axioms JsProof.Test262.EvalOtherRealm.Read.script
#print axioms JsProof.Test262.EvalOtherRealm.parse
#print axioms JsProof.Test262.EvalOtherRealm.parse_iff
#print axioms JsProof.Test262.EvalOtherRealm.argument
#print axioms JsProof.Test262.EvalOtherRealm.run
#print axioms JsProof.Test262.EvalOtherRealm.Trace
#print axioms JsProof.Test262.EvalOtherRealm.run_iff
#print axioms JsProof.Test262.EvalOtherRealm.Trace.effects
#print axioms JsProof.Test262.EvalOtherRealm.Effects
#print axioms JsProof.Test262.EvalOtherRealm.check
#print axioms JsProof.Test262.EvalOtherRealm.check_iff
#print axioms JsProof.Test262.EvalOtherRealm.Pass
#print axioms JsProof.Test262.EvalOtherRealm.pass_both
#print axioms JsProof.Test262.EvalOtherRealm.replay
#print axioms JsProof.Test262.EvalOtherRealm.Pass.effects
#print axioms JsProof.Test262.EvalOtherRealm.Tests.importedAlias
#print axioms JsProof.Test262.EvalOtherRealm.Tests.crossedName
#print axioms JsProof.Test262.EvalOtherRealm.Tests.strictString
#print axioms JsProof.Test262.EvalOtherRealm.Tests.ignoredStatement
#print axioms JsProof.Test262.EvalOtherRealm.Tests.wrongReply
#print axioms JsProof.Test262.EvalOtherRealm.Tests.badGlobals
#print axioms JsProof.Test262.EvalOtherRealm.Tests.deniedReference
