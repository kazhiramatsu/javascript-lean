import Test262ClassicForLabelRead
import ObjectCountedLoop
import Test262AsyncFromSyncSyntax

/-!
The text arguments denotes a label, not a reference to the arguments object. UpdateEmpty carries the increment value before the labelled transfer. The repeated loop has an exact head-visit count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassLabels
open JsProof.Objects
open JsProof.Values (Text Number)
open GeneratorMeta (V key flag num ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight numberToken textToken)

open ForOf (Exit Scalar)
open ClassicForLabel (Counter Span scan execution discharge Falling)
open ClassicFor (Execution)

def label := "arguments"
def preceding (how : Bool) (n : Nat) : Exit :=
  let jump := if how then Exit.next (some label) none else Exit.stop (some label) none
  jump.fill (some (.num (n+1)))

def forever : Counter Nat where
  init := id
  left _ := 1
  body n := (preceding false n,n+1)
  bump := id
  labels := [label]

theorem break_rank : Falling forever := by
  intro s _ go
  cases go

theorem first_stop (n : Nat) :
    Execution forever.machine forever.labels 1 n
      ⟨.body,preceding false n,n+1⟩ ∧
    discharge (some label) (preceding false n) = .normal (some (.num (n+1))) :=
  ⟨execution break_rank n,rfl⟩

/-- The first component represents the block or arrow's local i,
the second the incremented outer counter. -/
def counted (limit : Nat) : Counter (Nat × Nat) where
  init s := (0,s.2)
  left s := limit - s.1
  body s := (preceding true s.2,s.1,s.2+1)
  bump s := (s.1+1,s.2)
  labels := [label]

theorem continue_rank (limit : Nat) : Falling (counted limit) := by
  intro s pos _
  change 0 < limit - s.1 at pos
  change limit - (s.1+1) + 1 = limit - s.1
  rw [← Nat.sub_sub,Nat.sub_add_cancel pos]

theorem steps (limit k i done : Nat) (v : Scalar) :
    (scan (counted limit) k v (i,done)).tests = k+1 ∧
    (scan (counted limit) k v (i,done)).final.state = (i+k,done+k) ∧
    (scan (counted limit) k v (i,done)).final.exit =
      .normal (some (if k = 0 then v else .num (done+k))) := by
  induction k generalizing i done v with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    have next := ih (i+1) (done+1) (.num (done+1))
    have run :
        scan (counted limit) (k+1) v (i,done) =
        let rest := scan (counted limit) k (.num (done+1)) (i+1,done+1)
        ⟨rest.tests+1,rest.final⟩ := rfl
    rw [run]
    dsimp only
    rw [next.1,next.2.1,next.2.2,Nat.succ_add,Nat.succ_add,Nat.succ_add]
    refine ⟨rfl,rfl,?_⟩
    cases k <;> rfl

theorem counted_steps (limit : Nat) :
    Execution (counted limit).machine [label] (limit+1) (0,0)
      ((counted limit).run (0,0)).final ∧
    ((counted limit).run (0,0)).final.state = (limit,limit) ∧
    discharge (some label) ((counted limit).run (0,0)).final.exit =
      .normal (some (if limit = 0 then .undef else .num limit)) := by
  obtain ⟨fuel,state,exit⟩ := steps limit limit 0 0 .undef
  have run := execution (continue_rank limit) (0,0)
  change Execution _ _ (scan (counted limit) limit .undef (0,0)).tests _ _ at run
  rw [fuel] at run
  rw [Nat.zero_add] at state exit
  exact ⟨run,state,by
    change discharge _ (scan (counted limit) limit .undef (0,0)).final.exit = _
    rw [exit];rfl⟩

def Numeric (limit : Nat) : Prop :=
  (∀ i, CountedLoop.compare i limit = decide (0 < limit - i)) ∧
    (∀ i, i < limit → CountedLoop.Increment i)

theorem accurate {limit : Nat} (safe : limit ≤ 2^53) : Numeric limit := by
  refine ⟨?_,fun _ before => CountedLoop.exact_increment (Nat.le_trans before safe)⟩
  intro i
  rw [CountedLoop.compare,Number.natural_lt_bound i safe]
  exact decide_eq_decide.mpr ⟨Nat.sub_pos_of_lt,Nat.lt_of_sub_pos⟩

end JsProof.Test262.ClassLabels
