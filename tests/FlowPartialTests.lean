import FlowSpecs

/-!
Partial correctness must not be obtained by disabling a transition.
An unbounded execution can visit an unauthorized request. A fault past
an actual return is reachable. The same fault after a divergent request
is unreachable. Both caller checks are independent of the postcondition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.PartialTests
open Partial

def step : Expansion Nat Bool Nat
  | true => .read fun n => .write (n+1) (.send true)
  | false => .read fun n => .write (n+1) (.done n)

def safe := plain step
def limited (n : Nat) : System Nat Bool Nat := ⟨step,fun _ t => t < n⟩
def any : Post Nat Nat := fun _ _ => True
def never : Post Nat Nat := fun _ _ => False
def after (b : Bool) : Plan Nat Bool Nat Nat := .request b (fun _ => .blocked "outside model")

def summary : Summary Nat Bool Nat :=
  ⟨fun _ _ => True,fun b s x t => b = false ∧ x = s ∧ t = s+1⟩

theorem closed : Closed safe summary := by
  intro b s _
  cases b with
  | false => exact ⟨rfl,rfl,rfl⟩
  | true =>
    refine ⟨trivial,trivial,?_⟩
    rintro _ _ ⟨bad,_⟩
    cases bad

theorem unreachable : Valid safe (after true) never 0 := by
  apply Partial.sound closed
  refine ⟨trivial,trivial,?_⟩
  rintro _ _ ⟨bad,_⟩
  cases bad

theorem divergent : VM.Spins step (VM.start (after true) 0) :=
  unreachable.spins_iff.mpr (fun ⟨_,_,_,no⟩ => no)

theorem reached (n : Nat) : Visits step (after true) 0 true n := by
  induction n with
  | zero => exact .here
  | succ n ih => exact ih.descend (.read (.write .here))

theorem forbidden (n : Nat) : ¬ Valid (limited n) (after true) any 0 :=
  fun ok => Nat.lt_irrefl n (ok.policy _ _ (reached n))

theorem blocked : ¬ Valid safe (after false) any 0 :=
  fun ok => ok.supported _ (.after trivial (.read (.write .done)) .unsupported)

theorem wrong_world : ¬ Valid safe (.send false) (fun _ t => t = 0) 0 := by
  intro ok
  have eq : 1 = 0 := ok.result 0 1 (.request trivial (.read (.write .done)) .done)
  cases eq

theorem supported : Valid safe (.send false) (fun x t => x = 0 ∧ t = 1) 0 :=
  Partial.sound closed ⟨trivial,trivial,fun _ _ result => result.2⟩

theorem terminating : wp safe (.send false) (fun x t => x = 0 ∧ t = 1) 0 :=
  total_iff.mpr ⟨supported,0,1,.request trivial (.read (.write .done)) .done⟩

theorem dishonest : ¬ Closed safe ⟨fun _ _ => True,fun _ _ _ _ => False⟩ :=
  fun ok => ok false 0 trivial

end JsProof.Flow.PartialTests

#print axioms JsProof.Flow.PartialTests.closed
#print axioms JsProof.Flow.PartialTests.unreachable
#print axioms JsProof.Flow.PartialTests.divergent
#print axioms JsProof.Flow.PartialTests.reached
#print axioms JsProof.Flow.PartialTests.forbidden
#print axioms JsProof.Flow.PartialTests.blocked
#print axioms JsProof.Flow.PartialTests.wrong_world
#print axioms JsProof.Flow.PartialTests.supported
#print axioms JsProof.Flow.PartialTests.terminating
#print axioms JsProof.Flow.PartialTests.dishonest
