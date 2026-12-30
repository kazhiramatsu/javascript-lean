import Test262ShadowEffectsProof
import Test262ProxyForwardRealm

/-!
Apply trap with one observable write before the attempted crossing.
The argument array retains the original object and not the new object
passed to the wrapped function. Reuse the proxy selection rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowEffects
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)

namespace Trap
open Objects Proxies Forward
open ProxyForward (innerId targetId handlerId trapId contextId arrayProto functionProto)
open ShadowCall (exposed)
open Objects.Assign (indexKey lengthKey)

abbrev Store := Heap (Option ObjectId)
def secret := ProxyForward.plain.put (GlobalVisibility.varKey "x") (.fresh (ShadowBase.num 2))
def plain := ProxyForward.plain.put (GlobalVisibility.varKey "x") (.fresh (ShadowBase.num 1))

def start : Store :=
  ProxyForward.initial none (ShadowBase.fn "" 0) (.trap "apply") .absent secret

def input : List Objects.Value := [.object contextId]
def site := listSite start arrayProto input

def blocked : Objects.BoundForward.Call (Option ObjectId) := fun h i _ xs => do
  guard (i = targetId)
  let [.object j] := xs | none
  guard (h.node j = some plain)
  let (.thrown 0 .typeError,_) ← invoke ShadowCall.run 2 ShadowCall.created
    (exposed (.constant (asNum 1))) .undef [.opaque .object] | none
  return (.typeError,h)

def trap : Objects.BoundForward.Call (Option ObjectId) := fun h i self xs => do
  guard (i = trapId ∧ self = .object handlerId)
  let [.object target,.primitive .undef,.object args] := xs | none
  guard (target = targetId)
  let t := {h with extra := some args}
  let (newObj,u) := t.allocate plain
  blocked u target .undef [.object newObj]

def machine := ProxyForward.invokes blocked (fun _ _ _ _ => none) trap
def ending := ({site.2 with extra := some site.1}.allocate plain).2

def Seen :=
  Arguments start arrayProto input site.1 site.2 ∧
  Forward.call machine 1 start innerId .undef input = some (.typeError,ending) ∧
  ending.extra = some site.1 ∧
  ProxyForward.getThrough ending site.1 (indexKey 0) = some (.object contextId) ∧
  ProxyForward.getThrough ending site.1 lengthKey = some (ShadowBase.num 1) ∧
  ending.node contextId = some secret ∧
  Applies ShadowCall.run 2 ShadowCall.created (exposed (.constant (asNum 1))) .undef
    [.opaque .object] (.thrown 0 .typeError,ShadowCall.created)

theorem trap_effects : Seen := by
  have chosen := Forward.selected_apply (m:=machine) (h:=start) (t:=start)
    (i:=innerId) (target:=targetId) (owner:=handlerId) (f:=trapId) (self:=.undef)
    (args:=input) (fuel:=0) rfl rfl (by decide)
  exact ⟨chosen.1,chosen.2.trans rfl,rfl,rfl,rfl,rfl,invoke_iff.mp rfl⟩

end Trap

end JsProof.Test262.ShadowEffects
