import Test262WhileEvalPlan

/-!
An input plan is a stream of already validated branch decisions for the actual control variable. The proof quantifies over every fallback, so no execution depends on what an exhausted stream might do. The postfix result and the updated store are separate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileEval
open ForOf (Exit Scalar)
open WhileLoop (Code Order Execution)
open ClassicFor (Final Trace)

structure State where
  i : Nat
  j : Nat
  moves : List Move

def Move.leave (e : Move) (i j : Nat) : Exit :=
  match e with
  | .inner => .normal (some (.num i))
  | .skip => (.next none none : Exit).fill (some .undef)
  | .count => .normal (some (.num j))

def Move.change (e : Move) (j : Nat) :=
  match e with
  | .count => j+1
  | _ => j

theorem Move.proceeds (e : Move) (i j : Nat) :
    (e.leave i j).continues [] = true := by cases e <;> rfl

theorem continue_empty (i j : Nat) (v : Scalar) :
    Move.skip.leave i j = .next none (some .undef) ∧
    (Move.skip.leave i j).carried v = .undef ∧ Move.skip.change j = j :=
  ⟨rfl,rfl,rfl⟩

theorem inner_postfix (i j : Nat) (v : Scalar) :
    (Move.inner.leave i j).carried v = .num i ∧
    (Move.count.leave i j).carried v = .num j :=
  ⟨rfl,rfl⟩

abbrev Fallback := Nat → Nat → Exit × State

def body (f : Fallback) : State → Exit × State
  | ⟨i,j,[]⟩ => f i j
  | ⟨i,j,e::es⟩ => (e.leave i j,⟨i+1,e.change j,es⟩)

def code (limit : Nat) (fallback : Fallback) : Code State :=
  ⟨fun s => (.ok (.primitive (.flag (decide (s.i < limit)))),s),body fallback⟩

def result : List Move → Nat → Nat → Scalar → Final State
  | [],i,j,v => ⟨.test,.normal (some v),⟨i,j,[]⟩⟩
  | e::es,i,j,v => result es (i+1) (e.change j) ((e.leave i j).carried v)

theorem trace (limit : Nat) (f : Fallback) (es : List Move) (i j : Nat) (v : Scalar)
    (count : i + es.length = limit) :
    Trace (code limit f).machine [] (es.length+1) (.more v ⟨i,j,es⟩) (result es i j v) := by
  induction es generalizing i j v with
  | nil =>
    change i = limit at count
    subst limit
    have done : (code i f).test ⟨i,j,[]⟩ = (.ok (.primitive (.flag false)),⟨i,j,[]⟩) := by
      simp only [code,Nat.lt_irrefl,decide_false]
    exact .next (.no done rfl) .done
  | cons e es ih =>
    have lt : i < limit := Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.succ_pos _)) count
    have next : (i+1)+es.length = limit := by rw [Nat.succ_add];exact count
    have test : (code limit f).test ⟨i,j,e::es⟩ =
        (.ok (.primitive (.flag true)),⟨i,j,e::es⟩) := by simp only [code,lt,decide_true]
    exact .next (.loop (u := ⟨i+1,e.change j,es⟩) (w := ⟨i+1,e.change j,es⟩)
      (z := ⟨i+1,e.change j,es⟩) test rfl rfl (e.proceeds i j) rfl rfl)
      (ih _ _ _ next)

def tests : Order → Nat → Nat
  | .pre,n => n+1
  | .post,n => n

theorem execution (o : Order) {limit i n es m} (plan : Plan m n i es)
    (count : i+n = limit) (positive : i < limit) (j : Nat) (f : Fallback) :
    Execution o (code limit f) [] (tests o n) ⟨i,j,es⟩ (result es i j .undef) := by
  have steps := trace limit f es i j .undef (by rw [plan.length,count])
  rw [plan.length] at steps
  have ran : Execution .pre (code limit f) [] (n+1) ⟨i,j,es⟩ (result es i j .undef) :=
    WhileLoop.equivalent.mpr steps
  cases o with
  | pre => exact ran
  | post =>
    have test : (code limit f).test ⟨i,j,es⟩ =
        (.ok (.primitive (.flag true)),⟨i,j,es⟩) := by simp only [code,positive,decide_true]
    exact (WhileLoop.shifted test rfl).mp ran

theorem final_state (es : List Move) (i j : Nat) (v : Scalar) :
    let last := result es i j v
    last.state.i = i+es.length ∧ j ≤ last.state.j ∧ last.state.j ≤ j+es.length ∧
    last.state.moves = [] ∧ ∃ value, last.exit = .normal (some value) := by
  induction es generalizing i j v with
  | nil => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _,rfl,v,rfl⟩
  | cons e es ih =>
    have ⟨a,b,c,d,k⟩ := ih (i+1) (e.change j) ((e.leave i j).carried v)
    have prev : j ≤ e.change j := by cases e <;> first | exact Nat.le_refl _ | exact Nat.le_succ _
    have up : e.change j ≤ j+1 := by cases e <;> first | exact Nat.le_refl _ | exact Nat.le_succ _
    rw [Nat.succ_add] at a
    refine ⟨a,Nat.le_trans prev b,Nat.le_trans c ?_,d,k⟩
    have next := Nat.add_le_add_right up es.length
    rw [Nat.succ_add] at next
    exact next

end JsProof.Test262.WhileEval
