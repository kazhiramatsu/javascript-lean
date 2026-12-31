import Test262IntlLegacyMatchPattern
import Test262IntlLegacyMatchRead
import ObjectIntlLegacyMatchSnapshot
import ObjectIntlLegacyMatchCall

/-!
Connect the first testIntl snapshot and every callback, including
successive constructors in one world. The reset and callback share a
realm. The sequence has no asynchronous jobs or user coercion hooks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLegacyMatch
open Values Objects


open Intl.LegacyMatch
open Objects.RegExpLegacyAccess (World Convert State Slot)
open Values (Text)
variable {S : Type}

def done : World S → List Setup → World S
  | h,[] => h
  | h,a::rest => done (finish a (reset h)) rest

structure Reset (h t : World S) : Prop where
  selected : Ran
  nodes : h.nodes = t.nodes
  retained : h.extra.external = t.extra.external
  updated : ∀ k, t.extra.slots k = some (value [] matched k)

def prior (s : S) (slots : Slot → Option Text) : World S :=
  {entry s {} with extra:=⟨s,slots⟩}

theorem first (s : S) (slots) : Reset (prior s slots) (entry s {}) := by
  refine ⟨ran,rfl,rfl,?_⟩
  intro k
  cases k with
  | field f => cases f <;> rfl
  | capture _ => rfl

theorem resets (h : World S) : Reset h (reset h) := ⟨ran,rfl,rfl,fun _ => rfl⟩

inductive Completed (cast : Convert S) : World S → List Setup → World S → Prop where
  | ended : Completed cast h [] h
  | once : Reset h k → Made a k → Equal (finish a k) cast labels →
    Completed cast (finish a k) xs t → Completed cast h (a::xs) t

theorem completed {h : World S} (r : Realm h) (cast : Convert S) (xs) :
    Completed cast h xs (done h xs) := by
  induction xs generalizing h with
  | nil => exact .ended
  | cons a xs ih =>
    have ready := made r.resetByMatch a
    exact .once (resets h) ready (Intl.LegacyMatch.matched ready.retained.toReady cast _)
      (ih ready.retained)

structure Passed (p : Program) : Prop where
  nonempty : p.calls.isEmpty = false
  execute : ∀ {T : Type} (s : T) slots (cast : Convert T),
    Reset (prior s slots) (entry s {}) ∧
    Saved cast (entry s {}) labels (initial s) ∧
    Completed cast (initial s) p.calls (done (initial s) p.calls)

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.not_eq_true'] at ok
  exact ⟨ok,fun s slots cast => ⟨first s slots,savedAll s cast,completed (start s) cast _⟩⟩

end JsProof.Test262.IntlLegacyMatch
