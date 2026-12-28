import Test262CallBase
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.CallBase.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def source (dest action : String) :=
  "var viaMember,viaCall;var obj={method:function(){viaCall=this;},get attribute(){" ++
  dest ++ "=this;}};with(obj){" ++ action ++ "attribute;}assert.sameValue(viaCall,obj,'one');assert.sameValue(viaMember,obj,'two');"

theorem distinct : test (source "viaMember" "method();") = true := by kernel_rfl
theorem duplicate : test (source "viaCall" "method();") = false := by kernel_rfl
theorem missed : test (source "viaMember" "") = false := by kernel_rfl
theorem extra : test (source "viaMember" "method();" ++ "obj.method();") = false := by kernel_rfl
theorem notStrict (s : String) : ¬ Pass true s := by intro ok; cases ok.1
theorem noBase (id : Nat) : withBase (.object id false) = .undef ∧ withBase (.frame id) = .undef :=
  ⟨rfl,rfl⟩
theorem reverse : check ⟨.member,.call⟩ = true := by kernel_rfl


end JsProof.Test262.CallBase.Tests

#print axioms JsProof.Test262.CallBase.withBase
#print axioms JsProof.Test262.CallBase.withBase_iff
#print axioms JsProof.Test262.CallBase.target
#print axioms JsProof.Test262.CallBase.targetOf
#print axioms JsProof.Test262.CallBase.located
#print axioms JsProof.Test262.CallBase.supplied
#print axioms JsProof.Test262.CallBase.masked
#print axioms JsProof.Test262.CallBase.lex
#print axioms JsProof.Test262.CallBase.Slot
#print axioms JsProof.Test262.CallBase.Slot.name
#print axioms JsProof.Test262.CallBase.Program
#print axioms JsProof.Test262.CallBase.Read.body
#print axioms JsProof.Test262.CallBase.Read.same
#print axioms JsProof.Test262.CallBase.parse
#print axioms JsProof.Test262.CallBase.Events
#print axioms JsProof.Test262.CallBase.Store
#print axioms JsProof.Test262.CallBase.setup
#print axioms JsProof.Test262.CallBase.write
#print axioms JsProof.Test262.CallBase.body
#print axioms JsProof.Test262.CallBase.calls
#print axioms JsProof.Test262.CallBase.ctx
#print axioms JsProof.Test262.CallBase.ops
#print axioms JsProof.Test262.CallBase.scope
#print axioms JsProof.Test262.CallBase.invoke
#print axioms JsProof.Test262.CallBase.access
#print axioms JsProof.Test262.CallBase.read
#print axioms JsProof.Test262.CallBase.first
#print axioms JsProof.Test262.CallBase.last
#print axioms JsProof.Test262.CallBase.methodFound
#print axioms JsProof.Test262.CallBase.called
#print axioms JsProof.Test262.CallBase.got
#print axioms JsProof.Test262.CallBase.invokedGetter
#print axioms JsProof.Test262.CallBase.observed
#print axioms JsProof.Test262.CallBase.slotResult
#print axioms JsProof.Test262.CallBase.check
#print axioms JsProof.Test262.CallBase.disjoint
#print axioms JsProof.Test262.CallBase.Effects
#print axioms JsProof.Test262.CallBase.check_iff
#print axioms JsProof.Test262.CallBase.hidden
#print axioms JsProof.Test262.CallBase.blocked
#print axioms JsProof.Test262.CallBase.Pass
#print axioms JsProof.Test262.CallBase.pass_sloppy
#print axioms JsProof.Test262.CallBase.replay
#print axioms JsProof.Test262.CallBase.Tests.distinct
#print axioms JsProof.Test262.CallBase.Tests.duplicate
#print axioms JsProof.Test262.CallBase.Tests.missed
#print axioms JsProof.Test262.CallBase.Tests.extra
#print axioms JsProof.Test262.CallBase.Tests.notStrict
#print axioms JsProof.Test262.CallBase.Tests.noBase
#print axioms JsProof.Test262.CallBase.Tests.reverse
