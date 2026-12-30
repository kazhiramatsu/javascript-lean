import ObjectIntlCanonicalTag
import ObjectStringSearchLimits

/-!
A deliberately small, alias-free fragment of the pinned helper's Unicode locale syntax. The absence of a singleton follows from subtag shape, not from testing the observed index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PrototypeTaint
open Values (Text)
open Options (ascii)
open Strings.Occurrence (At first first_none)

def short : Text → Bool
  | [_,_] => true
  | [a,b,45,_,d] => decide (a ≠ 45 ∧ b ≠ 45 ∧ d ≠ 45)
  | _ => false

def marker := ascii "-u-"
def accepted (s : Text) := short s && decide (Canonical.canonical s = some s)
def index (s : Text) : Int :=
  match first s marker 0 with
  | some i => .ofNat i
  | none => -1

theorem noSingleton {s : Text} (h : short s = true) (i : Nat) : ¬ At s marker i := by
  intro hit
  unfold short at h
  split at h
  next =>
    exact Nat.not_le_of_gt (show 2 < marker.length from Nat.lt_succ_self 2)
      (Strings.Occurrence.length_le hit)
  next a b c d =>
    obtain ⟨left,middle,last⟩ := of_decide_eq_true h
    have e := hit.2
    cases i with
    | zero => exact left (List.cons.inj (show [a,b,45] = [45,117,45] from e)).1
    | succ i =>
      cases i with
      | zero => exact middle (List.cons.inj (show [b,45,c] = [45,117,45] from e)).1
      | succ i =>
        cases i with
        | zero =>
          exact last (List.cons.inj (List.cons.inj (List.cons.inj
            (show [45,c,d] = [45,117,45] from e)).2).2).1
        | succ i =>
          exact Nat.not_le_of_gt (Nat.le_trans (show 6 ≤ 3+marker.length from Nat.le_refl _)
            (Nat.add_le_add_right (Nat.succ_le_succ (Nat.succ_le_succ
              (Nat.succ_le_succ (Nat.zero_le i)))) marker.length)) hit.1
  next => cases h

structure Default (s : Text) : Prop where
  shape : short s = true
  canonical : Canonical.Admitted s s
  excludes : ∀ i, ¬ At s marker i
  absent : index s = -1

theorem recognized {s : Text} (good : accepted s = true) : Default s := by
  rw [accepted,Bool.and_eq_true,decide_eq_true_eq] at good
  have none : first s marker 0 = none :=
    (first_none (Nat.zero_le _)).mpr fun i _ => noSingleton good.1 i
  exact ⟨good.1,Canonical.accepted good.2,noSingleton good.1,by rw [index,none]⟩

end JsProof.Objects.Intl.PrototypeTaint
