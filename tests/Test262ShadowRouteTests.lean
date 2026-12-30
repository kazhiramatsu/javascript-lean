import Test262ShadowRoute
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ShadowRoute.Tests

open JsProof.Values
open JsProof.Test262.ShadowCall (invoke)
open JsProof.Test262.GlobalVisibility (ascii)


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : invoke (run (interpret true)) 1 begin.fresh.fresh bridge .undef [.data (.text (ascii "globalThis.count"))] = none := by kernel_rfl
example : invoke (run (interpret true)) 2 begin.fresh.fresh bridge .undef [.data (.text (ascii "other.count"))] = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','m');globalThis.myValue='alpha';const realm1=new ShadowRealm();realm1.evaluate(\"globalThis.myValue='beta'\");const realm2Evaluate=realm1.evaluate(`const realm2=new ShadowRealm();(str)=>realm2.evaluate(str);`);realm2Evaluate(\"globalThis.myValue='gamma'\");assert.sameValue(globalThis.myValue,'alpha');assert.sameValue(realm1.evaluate('globalThis.myValue'),'beta');assert.sameValue(realm2Evaluate('globalThis.myValue'),'gamma');realm1.evaluate(\"globalThis.myValue='delta'\");assert.sameValue(globalThis.myValue,'alpha');assert.sameValue(realm1.evaluate('globalThis.myValue'),'delta');assert.sameValue(realm2Evaluate('globalThis.myValue'),'gamma');" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','m');globalThis.count=0;const realm1=new ShadowRealm();const r1wrapped=realm1.evaluate('globalThis.count=0;()=>globalThis.count+=1;');const realm2Evaluate=realm1.evaluate(`const realm2=new ShadowRealm();(str)=>realm2.evaluate(str);`);const r2wrapper=realm2Evaluate('globalThis.wrapped=undefined;globalThis.count=0;(fn)=>globalThis.wrapped=fn;');const rewrapped=r2wrapper(r1wrapped);assert.notSameValue(rewrapped,r1wrapped);const r2wrapped=realm2Evaluate('globalThis.wrapped');assert.notSameValue(r2wrapped,r1wrapped);assert.notSameValue(r2wrapped,rewrapped);assert.sameValue(realm1.evaluate('globalThis.count'),0,`my counter`);assert.sameValue(r2wrapped(),1);assert.sameValue(realm1.evaluate('globalThis.count'),1);assert.sameValue(rewrapped(),2);assert.sameValue(realm1.evaluate('globalThis.count'),2);assert.sameValue(realm2Evaluate('globalThis.count'),0);assert.sameValue(globalThis.count,0);" = some true := by kernel_rfl
example : inspect true "const realm1=new ShadowRealm();const realm2=new ShadowRealm();globalThis.count=0;assert.notSameValue(realm1,realm2);const r1wrapped=realm1.evaluate('globalThis.count=0;()=>globalThis.count+=1;');const r2wrapper=realm2.evaluate('globalThis.wrapped=undefined;globalThis.count=0;(fn)=>globalThis.wrapped=fn;');const rewrapped=r2wrapper(r1wrapped);assert.notSameValue(rewrapped,r1wrapped);const r2wrapped=realm2.evaluate('globalThis.wrapped');assert.notSameValue(r2wrapped,r1wrapped);assert.notSameValue(r2wrapped,rewrapped);assert.sameValue(realm1.evaluate('globalThis.count'),0,`my counter`);assert.sameValue(r2wrapped(),1);assert.sameValue(realm1.evaluate('globalThis.count'),1);assert.sameValue(rewrapped(),2);assert.sameValue(realm1.evaluate('globalThis.count'),2);assert.sameValue(realm2.evaluate('globalThis.count'),0);assert.sameValue(globalThis.count,0);" = some true := by kernel_rfl
example : interpret true (ascii "globalThis.count=0;()=>globalThis.count+=2;") = none := by kernel_rfl
example : interpret true (ascii "globalThis.count;globalThis.wrapped;") = none := by kernel_rfl
example : ShadowEffects.lineArrow [⟨.arrow,true⟩] = none := by kernel_rfl

end JsProof.Test262.ShadowRoute.Tests

#print axioms JsProof.Test262.ShadowRoute.Body
#print axioms JsProof.Test262.ShadowRoute.F
#print axioms JsProof.Test262.ShadowRoute.V
#print axioms JsProof.Test262.ShadowRoute.Request
#print axioms JsProof.Test262.ShadowRoute.Cells
#print axioms JsProof.Test262.ShadowRoute.Cells.read
#print axioms JsProof.Test262.ShadowRoute.Cells.write
#print axioms JsProof.Test262.ShadowRoute.independent
#print axioms JsProof.Test262.ShadowRoute.W
#print axioms JsProof.Test262.ShadowRoute.Outcome
#print axioms JsProof.Test262.ShadowRoute.evaluate
#print axioms JsProof.Test262.ShadowRoute.Decode
#print axioms JsProof.Test262.ShadowRoute.run
#print axioms JsProof.Test262.ShadowRoute.stable
#print axioms JsProof.Test262.ShadowRoute.relay
#print axioms JsProof.Test262.ShadowRoute.bridge
#print axioms JsProof.Test262.ShadowRoute.via
#print axioms JsProof.Test262.ShadowRoute.relayed
#print axioms JsProof.Test262.ShadowRoute.routed
#print axioms JsProof.Test262.ShadowRoute.outer
#print axioms JsProof.Test262.ShadowRoute.innerValues
#print axioms JsProof.Test262.ShadowRoute.link
#print axioms JsProof.Test262.ShadowRoute.Writes
#print axioms JsProof.Test262.ShadowRoute.written
#print axioms JsProof.Test262.ShadowRoute.zero
#print axioms JsProof.Test262.ShadowRoute.one
#print axioms JsProof.Test262.ShadowRoute.two
#print axioms JsProof.Test262.ShadowRoute.counter
#print axioms JsProof.Test262.ShadowRoute.begin
#print axioms JsProof.Test262.ShadowRoute.started
#print axioms JsProof.Test262.ShadowRoute.setup
#print axioms JsProof.Test262.ShadowRoute.installer
#print axioms JsProof.Test262.ShadowRoute.installed
#print axioms JsProof.Test262.ShadowRoute.stored
#print axioms JsProof.Test262.ShadowRoute.sentBack
#print axioms JsProof.Test262.ShadowRoute.lookedUp
#print axioms JsProof.Test262.ShadowRoute.saved
#print axioms JsProof.Test262.ShadowRoute.current
#print axioms JsProof.Test262.ShadowRoute.Identities
#print axioms JsProof.Test262.ShadowRoute.identities
#print axioms JsProof.Test262.ShadowRoute.Route
#print axioms JsProof.Test262.ShadowRoute.routed_calls
#print axioms JsProof.Test262.ShadowRoute.lex
#print axioms JsProof.Test262.ShadowRoute.global
#print axioms JsProof.Test262.ShadowRoute.create
#print axioms JsProof.Test262.ShadowRoute.myValue
#print axioms JsProof.Test262.ShadowRoute.numeric
#print axioms JsProof.Test262.ShadowRoute.interpret
#print axioms JsProof.Test262.ShadowRoute.linkScript
#print axioms JsProof.Test262.ShadowRoute.headAt
#print axioms JsProof.Test262.ShadowRoute.quoteAt
#print axioms JsProof.Test262.ShadowRoute.action
#print axioms JsProof.Test262.ShadowRoute.bridgeSetup
#print axioms JsProof.Test262.ShadowRoute.assertionEnd
#print axioms JsProof.Test262.ShadowRoute.snapshot
#print axioms JsProof.Test262.ShadowRoute.firstView
#print axioms JsProof.Test262.ShadowRoute.ne
#print axioms JsProof.Test262.ShadowRoute.Texts
#print axioms JsProof.Test262.ShadowRoute.Program
#print axioms JsProof.Test262.ShadowRoute.Encodes
#print axioms JsProof.Test262.ShadowRoute.Link
#print axioms JsProof.Test262.ShadowRoute.Encodes.link
#print axioms JsProof.Test262.ShadowRoute.Program.Expected
#print axioms JsProof.Test262.ShadowRoute.Program.Effect
#print axioms JsProof.Test262.ShadowRoute.effects
#print axioms JsProof.Test262.ShadowRoute.approved
#print axioms JsProof.Test262.ShadowRoute.Observed
#print axioms JsProof.Test262.ShadowRoute.approved_iff
#print axioms JsProof.Test262.ShadowRoute.counterScript
#print axioms JsProof.Test262.ShadowRoute.reading
#print axioms JsProof.Test262.ShadowRoute.values
#print axioms JsProof.Test262.ShadowRoute.parse
#print axioms JsProof.Test262.ShadowRoute.Pass
#print axioms JsProof.Test262.ShadowRoute.verified
#print axioms JsProof.Test262.ShadowRoute.Pass.replay
