import Test262ShadowCatalogue
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ShadowCatalogue.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : terminated [⟨.word "const",false⟩] = none := by kernel_rfl
example : terminated [⟨.word "const",true⟩] = some [⟨.word "const",true⟩] := by kernel_rfl
example : enteredAs .ordinary [⟨.word "let",false⟩] = none := by kernel_rfl
example : (lex "r.evaluate('pFn.secret')").toOption.bind usedAt = none := by kernel_rfl
example : approved true ⟨GlobalVisibility.ascii "function",true,.undef,.undef,[],[]⟩ = false := by kernel_rfl
example : ShadowEffects.compute .times (ShadowEffects.asNum 7) (ShadowEffects.asNum 2)
    = some (ShadowEffects.asNum 14) := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();r.evaluate(`function fn(){return 42;}globalThis.arrow=x=>x*2;globalThis.pFn=new Proxy(fn,{apply(){pFn.used=1;return 39;}});async function aFn(){return 1;}function*genFn(){return 1;}fn.x='secrets';arrow.x='secrets';pFn.x='secrets';aFn.x='secrets';genFn.x='secrets';`);\nconst wrappedOrdinary=r.evaluate('fn');\nassert.sameValue(typeof wrappedOrdinary,'function','m');\nassert.sameValue(wrappedOrdinary(),42,'m');\nassert.sameValue(wrappedOrdinary.x,undefined,'m');\nconst wrappedArrow=r.evaluate('arrow');\nassert.sameValue(typeof wrappedArrow,'function','m');\nassert.sameValue(wrappedArrow(13),26,'m');\nassert.sameValue(wrappedArrow.x,undefined,'m');\nconst wrappedProxied=r.evaluate('pFn');\nassert.sameValue(typeof wrappedProxied,'function','m');\nassert.sameValue(r.evaluate('pFn.used'),undefined,'m');\nassert.sameValue(wrappedProxied(),39,'m');\nassert.sameValue(r.evaluate('pFn.used'),1,'m');\nassert.sameValue(wrappedProxied.x,undefined,'m');\nconst wrappedAsync=r.evaluate('aFn');\nassert.sameValue(typeof wrappedAsync,'function','m');\nassert.throws(TypeError,()=>wrappedAsync(),'m');\nassert.sameValue(wrappedAsync.x,undefined,'m');\nconst wrappedGenerator=r.evaluate('genFn');\nassert.sameValue(typeof wrappedGenerator,'function','m');\nassert.throws(TypeError,()=>wrappedGenerator(),'m');\nassert.sameValue(wrappedGenerator.x,undefined,'m');\n" = some true := by kernel_rfl

end JsProof.Test262.ShadowCatalogue.Tests

#print axioms JsProof.Test262.ShadowCatalogue.Store
#print axioms JsProof.Test262.ShadowCatalogue.path
#print axioms JsProof.Test262.ShadowCatalogue.api
#print axioms JsProof.Test262.ShadowCatalogue.blank
#print axioms JsProof.Test262.ShadowCatalogue.x
#print axioms JsProof.Test262.ShadowCatalogue.used
#print axioms JsProof.Test262.ShadowCatalogue.value
#print axioms JsProof.Test262.ShadowCatalogue.set
#print axioms JsProof.Test262.ShadowCatalogue.installed
#print axioms JsProof.Test262.ShadowCatalogue.staged
#print axioms JsProof.Test262.ShadowCatalogue.populated
#print axioms JsProof.Test262.ShadowCatalogue.bindings
#print axioms JsProof.Test262.ShadowCatalogue.Built
#print axioms JsProof.Test262.ShadowCatalogue.built
#print axioms JsProof.Test262.ShadowCatalogue.trap
#print axioms JsProof.Test262.ShadowCatalogue.machine
#print axioms JsProof.Test262.ShadowCatalogue.array
#print axioms JsProof.Test262.ShadowCatalogue.after
#print axioms JsProof.Test262.ShadowCatalogue.Changed
#print axioms JsProof.Test262.ShadowCatalogue.changed
#print axioms JsProof.Test262.ShadowCatalogue.Kind
#print axioms JsProof.Test262.ShadowCatalogue.Kind.index
#print axioms JsProof.Test262.ShadowCatalogue.Native
#print axioms JsProof.Test262.ShadowCatalogue.F
#print axioms JsProof.Test262.ShadowCatalogue.V
#print axioms JsProof.Test262.ShadowCatalogue.W
#print axioms JsProof.Test262.ShadowCatalogue.target
#print axioms JsProof.Test262.ShadowCatalogue.wrapper
#print axioms JsProof.Test262.ShadowCatalogue.plain
#print axioms JsProof.Test262.ShadowCatalogue.noVisibleX
#print axioms JsProof.Test262.ShadowCatalogue.invisible
#print axioms JsProof.Test262.ShadowCatalogue.invokeProxy
#print axioms JsProof.Test262.ShadowCatalogue.multiply
#print axioms JsProof.Test262.ShadowCatalogue.run
#print axioms JsProof.Test262.ShadowCatalogue.stable
#print axioms JsProof.Test262.ShadowCatalogue.outer
#print axioms JsProof.Test262.ShadowCatalogue.index
#print axioms JsProof.Test262.ShadowCatalogue.advance
#print axioms JsProof.Test262.ShadowCatalogue.fetched
#print axioms JsProof.Test262.ShadowCatalogue.Imported
#print axioms JsProof.Test262.ShadowCatalogue.imported
#print axioms JsProof.Test262.ShadowCatalogue.direct
#print axioms JsProof.Test262.ShadowCatalogue.doubled
#print axioms JsProof.Test262.ShadowCatalogue.applied
#print axioms JsProof.Test262.ShadowCatalogue.objects
#print axioms JsProof.Test262.ShadowCatalogue.returned
#print axioms JsProof.Test262.ShadowCatalogue.initialPromises
#print axioms JsProof.Test262.ShadowCatalogue.settled
#print axioms JsProof.Test262.ShadowCatalogue.settledPromise
#print axioms JsProof.Test262.ShadowCatalogue.no_pending
#print axioms JsProof.Test262.ShadowCatalogue.activation
#print axioms JsProof.Test262.ShadowCatalogue.suspended
#print axioms JsProof.Test262.ShadowCatalogue.not_started
#print axioms JsProof.Test262.ShadowCatalogue.origin
#print axioms JsProof.Test262.ShadowCatalogue.entered
#print axioms JsProof.Test262.ShadowCatalogue.sent
#print axioms JsProof.Test262.ShadowCatalogue.edited
#print axioms JsProof.Test262.ShadowCatalogue.rejected
#print axioms JsProof.Test262.ShadowCatalogue.Calls
#print axioms JsProof.Test262.ShadowCatalogue.calls
#print axioms JsProof.Test262.ShadowCatalogue.lex
#print axioms JsProof.Test262.ShadowCatalogue.setup
#print axioms JsProof.Test262.ShadowCatalogue.Kind.name
#print axioms JsProof.Test262.ShadowCatalogue.Kind.label
#print axioms JsProof.Test262.ShadowCatalogue.Probe
#print axioms JsProof.Test262.ShadowCatalogue.enteredAs
#print axioms JsProof.Test262.ShadowCatalogue.enter
#print axioms JsProof.Test262.ShadowCatalogue.hidden
#print axioms JsProof.Test262.ShadowCatalogue.rejectedAt
#print axioms JsProof.Test262.ShadowCatalogue.usedAt
#print axioms JsProof.Test262.ShadowCatalogue.Program
#print axioms JsProof.Test262.ShadowCatalogue.terminated
#print axioms JsProof.Test262.ShadowCatalogue.parse
#print axioms JsProof.Test262.ShadowCatalogue.recordFor
#print axioms JsProof.Test262.ShadowCatalogue.Expected
#print axioms JsProof.Test262.ShadowCatalogue.approved
#print axioms JsProof.Test262.ShadowCatalogue.Observed
#print axioms JsProof.Test262.ShadowCatalogue.approved_iff
#print axioms JsProof.Test262.ShadowCatalogue.Pass
#print axioms JsProof.Test262.ShadowCatalogue.verified
#print axioms JsProof.Test262.ShadowCatalogue.Pass.replay
