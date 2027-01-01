import JSiteBase

/-!
A conclusion input is matched against a supplied runtime term. Recover
the exact tag, in-order children and their individual safety without
assuming the safety of the pattern. This does not assert that arbitrary
typed inputs have such a match.
-/
namespace JsProof.JSCert.Typed.Total.Site
open Concrete
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem node_iff {k : String} {xs : List T}
    (r : route k xs.length = some (k, xs.length, "node")) (tag : String) (ys : List T) :
    op {} k xs = .node tag ys ↔ k = tag ∧ xs = ys ∧ xs.all T.ok = true := by
  unfold route at r
  cases h : xs.all T.ok <;> simp [op, h, r]

theorem member_clean {k tag : String} {xs ys : List T} {child : T}
    (r : route k xs.length = some (k, xs.length, "node"))
    (matched : op {} k xs = .node tag ys) (position : child ∈ ys) :
    child.ok = true := by
  obtain ⟨_, e, h⟩ := (node_iff r tag ys).mp matched
  exact List.all_eq_true.mp h child (e.symm ▸ position)

theorem matched_clean {s : Ty} {k tag : String} {xs ys : List T} (x : E s)
    (r : route k xs.length = some (k, xs.length, "node"))
    (rep : x.val = op {} k xs) (matched : x.val = .node tag ys) :
    Safe x := by
  obtain ⟨_, e, h⟩ := (node_iff r tag ys).mp (rep.symm.trans matched)
  apply safe
  rw [matched, T.ok, ← e, h]

end JsProof.JSCert.Typed.Total.Site
