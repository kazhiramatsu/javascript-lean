import Test262FunctionNameForTable

/-! For-of consumes the table iterator to completion. BindingInitialization on each pair reads only two values and closes that iterator without asking for a third. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameFor
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)

open ArgumentIteratorFrames (references traversed Walked walked)

def Pair (x : Sample) :=
  let s : Destructuring.State := {}
  let t := s.push (.step true)
  let u := t.push (.step true)
  (Destructuring.step true (.array [.str x.code,.flag x.named])).run s =
    some (.ok (some (.str x.code,.array [.flag x.named])),t) ∧
  (Destructuring.step true (.array [.flag x.named])).run t =
    some (.ok (some (.flag x.named,.array [])),u) ∧
  (Destructuring.cleanup (.array [])).run u = some (.ok true,u.push .close)

theorem pair (x : Sample) : Pair x := ⟨rfl,rfl,rfl⟩

inductive Body (P : Sample → Prop) : Nat → List V → List Sample → Prop where
  | nil : Body P k [] []
  | step : Pair x → P x → Body P (k+1) vs xs → Body P k (.object k::vs) (x::xs)

def Checked (P : Sample → Prop) (xs : List Sample) :=
  ∃ vs, Walked xs.length vs ∧ Body P 2 vs xs

def checkAll (test : Sample → Bool) (xs : List Sample) :=
  decide (traversed xs.length = some (references 2 xs.length)) && xs.all test

theorem ordered {P : Sample → Prop} {test : Sample → Bool} {xs : List Sample}
    (proof : ∀ {x}, test x = true → P x) (ok : xs.all test = true) (k : Nat) :
    Body P k (references k xs.length) xs := by
  induction xs generalizing k with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .step (pair _) (proof yes) (ih rest _)

theorem checked {P : Sample → Prop} {test : Sample → Bool} {xs}
    (proof : ∀ {x}, test x = true → P x) (ok : checkAll test xs = true) : Checked P xs := by
  obtain ⟨walk,body⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨_,walked (of_decide_eq_true walk),ordered proof body _⟩

end JsProof.Test262.FunctionNameFor
