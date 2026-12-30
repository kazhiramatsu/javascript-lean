import Test262RegExpFrozenRealm
import Test262IntrinsicOwnMaterialize

/-! Each descriptor observation allocates a new ordinary object
and reads writable and value from that object. The original frozen
receiver and all previously returned descriptors survive. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpFrozen
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpCursor (Context Method)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpExecArguments (read Saw saw)
open IntrinsicOwn (getOwnDescriptor)

structure Probe where
  writable : Bool
  value : Nat
  deriving Lean.ToExpr

def inspect (i : ObjectId) (p : Probe) (h : World) : Option World := do
  if resolve h descriptorPath then
    let (.normal (.object j),t) ← getOwnDescriptor h i 0 lastKey | none
    if read t j (key "writable") (.flag p.writable) &&
        read t j (key "value") (.number (.ofNat p.value)) then some t else none
  else none

structure Inspected (i : ObjectId) (p : Probe) (h t : World) : Prop where
  resolved : Resolved h descriptorPath
  descriptor : ∃ j, j ≠ i ∧ getOwnDescriptor h i 0 lastKey = some (.normal (.object j),t) ∧
    IntrinsicOwn.Fresh h t 0 j desc ∧ Saw t j (key "writable") (.flag p.writable) ∧
    Saw t j (key "value") (.number (.ofNat p.value))
  frozen : Installed t i

theorem inspected (node : Installed h i) (ok : inspect i p h = some t) :
    Inspected i p h t := by
  obtain ⟨j,u,returned,fresh⟩ := IntrinsicOwn.returned node properties.1 0
  unfold inspect at ok
  split at ok
  next yes =>
    rw [returned] at ok
    change (if read u j (key "writable") (.flag p.writable) &&
        read u j (key "value") (.number (.ofNat p.value)) then some u else none) = some t at ok
    split at ok
    next checked =>
      cases ok
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp checked
      exact ⟨resolved yes,⟨j,fresh.distinct node,returned,fresh,saw left,saw right⟩,fresh.preserves node⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpFrozen
