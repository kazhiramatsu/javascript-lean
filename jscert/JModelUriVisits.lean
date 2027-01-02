import JModelUriCatch
import JModelCounted

/-!
Reify the choices made by each catch as an index-to-message map.
A finite trace needs no choice principle. The same construction works
one level up, where each row carries a separate message map.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.UriFailure
open Objects Test262 Test262.UriReject
open Test262.ErrorFamily (World Message)
open Values (Text)
open Flow.Linear (Code machine require require_iff)
open Flow (Runs)
variable {h t u : World} {s : Text} {m : UriCodec.Mode} {msg : Message}
  {a : UriReject.Program} {i n : Nat}

variable {A : Type} {code : Nat → A → Code World Unit}
  {policy other : Nat → A} {step : Nat → World → World → Prop}

def walk (code : Nat → A → Code World Unit) (policy : Nat → A) :=
  Counted.visits (fun j => code j (policy j))

theorem first :
    Runs machine (walk code policy i (n+1)) h () t ↔
      ∃ u, Runs machine (code i (policy i)) h () u ∧
        Runs machine (walk code policy (i+1) n) u () t := by
  rw [walk,Nat.add_comm n 1,Counted.cut]
  exact exists_congr fun _ => and_congr Counted.singleton Iff.rfl

theorem tail_agrees (eq : ∀ j, i ≤ j → policy j = other j) :
    Runs machine (walk code policy i n) h () t ↔
    Runs machine (walk code other i n) h () t := by
  induction n generalizing t with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [walk,Counted.next,walk,Counted.next]
    apply exists_congr
    intro w
    apply and_congr ih
    rw [eq _ (Nat.le_add_right i n)]

theorem project
    (one : ∀ j x {h t}, Ready h → Runs machine (code j x) h () t → Ready t ∧ step j h t)
    (ready : Ready h) (run : Runs machine (walk code policy i n) h () t) :
    Ready t ∧ Repeated step i n h t := by
  induction n generalizing i h with
  | zero => cases Counted.zero.mp run; exact ⟨ready,.done⟩
  | succ n ih =>
    obtain ⟨_,head,more⟩ := first.mp run
    obtain ⟨stable,observed⟩ := one _ _ ready head
    obtain ⟨last,tail⟩ := ih stable more
    exact ⟨last,.next observed tail⟩

theorem realize (fallback : A)
    (one : ∀ j {h t}, Ready h → step j h t → Ready t ∧ ∃ x, Runs machine (code j x) h () t)
    (ready : Ready h) (all : Repeated step i n h t) :
    Ready t ∧ ∃ policy, Runs machine (walk code policy i n) h () t := by
  induction all with
  | done => exact ⟨ready,fun _ => fallback,.done⟩
  | @next j h mid k t head _ ih =>
    obtain ⟨stable,x,run⟩ := one _ ready head
    obtain ⟨last,tail,more⟩ := ih stable
    let plan := fun u => if u = j then x else tail u
    refine ⟨last,plan,first.mpr ⟨mid,?_,?_⟩⟩
    · rw [show plan j = x from ite_eq_left rfl]
      exact run
    · refine (tail_agrees (policy := tail) (other := plan) ?_).mp more
      intro u lt
      exact (ite_eq_right (Nat.ne_of_gt lt)).symm

theorem total
    (one : ∀ j, i ≤ j → j < i+n → ∀ h, Ready h → ∃ t, Ready t ∧ Runs machine (code j (policy j)) h () t)
    (ready : Ready h) : ∃ t, Ready t ∧ Runs machine (walk code policy i n) h () t := by
  induction n generalizing i h with
  | zero => exact ⟨_,ready,.done⟩
  | succ n ih =>
    obtain ⟨mid,stable,head⟩ :=
      one i (Nat.le_refl _) (Nat.lt_succ_of_le (Nat.le_add_right i n)) h ready
    have shift : i+1+n = i+(n+1) := by rw [Nat.succ_add,Nat.add_succ]
    obtain ⟨last,done,more⟩ := ih (i := i+1)
      (fun j left right => one j (Nat.le_trans (Nat.le_succ _) left) (shift ▸ right)) stable
    exact ⟨last,done,first.mpr ⟨mid,head,more⟩⟩

end JsProof.JSCert.Registered.UriFailure
