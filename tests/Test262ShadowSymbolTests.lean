import Test262ShadowSymbol
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ShadowSymbol.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : Evidence [] [] [] := every_registry Symbols.empty_earlier _ _
example : Symbols.intern [107] [.registered [107]] = (Symbols.firstFree,[.registered [107]]) := by kernel_rfl
example : constructorCall false [⟨.word "Symbol",false⟩,⟨.lp,false⟩,⟨.rp,false⟩] = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const s=r.evaluate(\"Symbol('k')\");assert.sameValue(typeof s,\"symbol\");assert.sameValue(s.constructor,Symbol,\"here\");assert.sameValue(Object.getPrototypeOf(s),Symbol.prototype);assert.sameValue(Symbol.prototype.toString.call(s),\"Symbol(k)\");const shadowX=r.evaluate(\"Symbol.for('k')\");const myX=Symbol.for('k')\nassert.sameValue(shadowX,myX,'match');assert.sameValue(Symbol.keyFor(shadowX),'k');assert.sameValue(Symbol.keyFor(s),undefined);const {get:description}=Object.getOwnPropertyDescriptor(Symbol.prototype,'description');assert.sameValue(description.call(s),'k');" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const s=r.evaluate(\"Symbol('k')\");assert.sameValue(typeof s,\"symbol\");assert.sameValue(s.constructor,Symbol,\"here\");assert.sameValue(Object.getPrototypeOf(s),Symbol.prototype);assert.sameValue(Symbol.prototype.toString.call(s),\"Symbol(k)\");const shadowX=r.evaluate(\"Symbol.for('k')\");const myX=Symbol.for('v')\nassert.sameValue(shadowX,myX,'match');assert.sameValue(Symbol.keyFor(shadowX),'k');assert.sameValue(Symbol.keyFor(s),undefined);const {get:description}=Object.getOwnPropertyDescriptor(Symbol.prototype,'description');assert.sameValue(description.call(s),'k');" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const s=r.evaluate(\"Symbol('k')\");assert.sameValue(typeof s,\"symbol\");assert.sameValue(s.constructor,Symbol,\"here\");assert.sameValue(Object.getPrototypeOf(s),Symbol.prototype);assert.sameValue(Symbol.prototype.toString.call(s),\"Symbol(k)\");const shadowX=r.evaluate(\"Symbol.for('k')\");const myX=Symbol.for('k')\nassert.sameValue(shadowX,myX,'match');assert.sameValue(Symbol.keyFor(shadowX),'k');assert.sameValue(Symbol.keyFor(s),'k');const {get:description}=Object.getOwnPropertyDescriptor(Symbol.prototype,'description');assert.sameValue(description.call(s),'k');" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const s=r.evaluate(\"Symbol('k')\");assert.sameValue(typeof s,\"symbol\");assert.sameValue(s.constructor,Symbol,\"here\");assert.sameValue(Object.getPrototypeOf(s),Symbol.prototype);assert.sameValue(Symbol.prototype.toString.call(s),\"Symbol(k)\");const shadowX=r.evaluate(\"Symbol.for('k')\");const myX=Symbol.for('k') assert.sameValue(shadowX,myX,'match');assert.sameValue(Symbol.keyFor(shadowX),'k');assert.sameValue(Symbol.keyFor(s),undefined);const {get:description}=Object.getOwnPropertyDescriptor(Symbol.prototype,'description');assert.sameValue(description.call(s),'k');" = none := by kernel_rfl

end JsProof.Test262.ShadowSymbol.Tests

#print axioms JsProof.Test262.ShadowSymbol.created
#print axioms JsProof.Test262.ShadowSymbol.Private
#print axioms JsProof.Test262.ShadowSymbol.Crossed
#print axioms JsProof.Test262.ShadowSymbol.crossed
#print axioms JsProof.Test262.ShadowSymbol.receiver
#print axioms JsProof.Test262.ShadowSymbol.text
#print axioms JsProof.Test262.ShadowSymbol.Evidence
#print axioms JsProof.Test262.ShadowSymbol.every_registry
#print axioms JsProof.Test262.ShadowSymbol.lex
#print axioms JsProof.Test262.ShadowSymbol.Program
#print axioms JsProof.Test262.ShadowSymbol.Expected
#print axioms JsProof.Test262.ShadowSymbol.approved
#print axioms JsProof.Test262.ShadowSymbol.Observed
#print axioms JsProof.Test262.ShadowSymbol.approved_iff
#print axioms JsProof.Test262.ShadowSymbol.constructorCall
#print axioms JsProof.Test262.ShadowSymbol.keyRead
#print axioms JsProof.Test262.ShadowSymbol.statement
#print axioms JsProof.Test262.ShadowSymbol.parse
#print axioms JsProof.Test262.ShadowSymbol.Pass
#print axioms JsProof.Test262.ShadowSymbol.verified
#print axioms JsProof.Test262.ShadowSymbol.Pass.replay
