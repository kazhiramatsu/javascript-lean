import ObjectPrototype
import ObjectProxyDispatch
import ObjectAssignPlan

/-!
ECMA-262 2025 §10.1.2.1. The first link in this restricted
OrdinarySetPrototypeOf walk is a distinct exotic object. The walk
stops at this identity before invoking any proxy internal method.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Prototypes
open Values

open Proxies
variable {S : Type}

/-- Succeeds for the changing case with a fresh head proxy only. -/
def attach (link : Heap S → ObjectId → Link) (h : Heap S) (i p : ObjectId) : Option (Heap S) := do
  let o ← h.node i
  let _ ← h.node p
  if link h i = .ordinary ∧ link h p ≠ .ordinary ∧
    o.prototype ≠ some p ∧ o.extensible = true then return replace h i o (some p)
  else none

variable {link : Heap S → ObjectId → Link} {h t : Heap S} {i p : ObjectId}

theorem attached (ok : attach link h i p = some t) :
    ∃ o other, h.node i = some o ∧ h.node p = some other ∧ link h i = .ordinary ∧
      link h p ≠ .ordinary ∧ i ≠ p ∧ o.prototype ≠ some p ∧ o.extensible = true ∧
      t = replace h i o (some p) ∧ t.node i = some {o with prototype:=some p} ∧
      ∀ j, j ≠ i → t.node j = h.node j := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,live,rest⟩ := Assign.bind_some_iff.mp rest
  by_cases check : link h i = .ordinary ∧ link h p ≠ .ordinary ∧
      o.prototype ≠ some p ∧ o.extensible = true
  · rw [ite_eq_left check] at rest
    cases rest
    obtain ⟨ordinary,other,change,open_⟩ := check
    have different : i ≠ p := fun eq => other (eq ▸ ordinary)
    exact ⟨_,_,node,live,ordinary,other,different,change,open_,rfl,replace_hit node _,
      fun _ ne => replace_other node _ ne⟩
  · rw [ite_eq_right check] at rest
    cases rest

end JsProof.Objects.Prototypes
