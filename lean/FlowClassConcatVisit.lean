import FlowClassConcatSelect

/-! One VM for both budgets. The reserved variant checks a whole chunk
    in advance, the streamed variant executes the available prefix first. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ConcatSchedule
open Objects
open Objects.ArrayConcat (Ops Chunk)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

def beginCall (m : Methods S Q R) (v : Objects.Value) : Code S Q R (ObjectId × ObjectId) :=
  next (IndexSearch.boxed m.range.edit.base v) fun i =>
    Coercion.transform (m.range.edit.allocate i 0) (Outcome.map fun target => (i,target))

theorem begin_iff (ok : Models sys m ops) (v) :
    Implements sys (beginCall m v) (fun h => ArrayConcat.beginCall ops h v) :=
  chain (IndexSearch.boxed_iff ok.range.edit.base v) fun i =>
    ObjectEffect.map (ok.range.edit.allocate i 0) (Outcome.map fun target => (i,target))

def finish (m : Methods S Q R) (target cursor : Nat) : Code S Q R Objects.Value :=
  Coercion.transform (m.range.edit.put target Assign.lengthKey (ArrayCallback.indexValue cursor))
    (Outcome.map fun _ => Objects.Value.object target)

theorem finish_iff (ok : Models sys m ops) (i n) :
    Implements sys (finish m i n) (fun h => ArrayConcat.finish ops i h n) :=
  ObjectEffect.map (ok.range.edit.put i Assign.lengthKey (ArrayCallback.indexValue n))
    (Outcome.map fun _ => Objects.Value.object i)

inductive Budget where
  | reserve
  | stream

def write (m : Methods S Q R) (mode : Budget) (target limit n : Nat)
    (c : Chunk) (tail : Code S Q R Objects.Value) : Code S Q R Objects.Value :=
  match mode with
  | .reserve => if n + c.width ≤ limit then
      next (RangeSchedule.walk m.range (c.jobs target n)) fun _ => tail
    else .blocked "unreserved chunk"
  | .stream => next (RangeSchedule.walk m.range (c.view target n limit)) fun _ =>
    if n + c.width ≤ limit then tail else .blocked "short chunk"

def walk (m : Methods S Q R) (mode : Budget) (target limit n : Nat) :
    List Objects.Value → Code S Q R Objects.Value
  | [] => finish m target n
  | v :: vs => next (select m n v) fun c =>
      write m mode target limit n c (walk m mode target limit (n+c.width) vs)

theorem reserved (ok : Models sys m ops) (target limit n vs) :
    Implements sys (walk m .reserve target limit n vs)
      (fun h => ArrayConcat.visit ops target limit h n vs) := by
  induction vs generalizing n with
  | nil => exact finish_iff ok target n
  | cons v vs ih =>
    intro h out t
    rw [walk]
    refine chain
      (g := fun c u => if n + c.width ≤ limit then
        (ArrayRange.perform ops.range u (c.jobs target n)).bind fun written =>
          Outcome.bind written fun _ w => ArrayConcat.visit ops target limit w (n+c.width) vs
        else none)
      (select_iff ok n v) ?_
    intro c u a w
    dsimp only [write]
    by_cases small : n + c.width ≤ limit
    · rw [ite_eq_left small,ite_eq_left small]
      exact chain (RangeSchedule.walk_iff ok.range (c.jobs target n)) fun _ => ih (n+c.width)
    rw [ite_eq_right small,ite_eq_right small]
    exact Implements.blocked _

theorem streamed (ok : Models sys m ops) (target limit n vs) :
    Implements sys (walk m .stream target limit n vs)
      (fun h => ArrayConcat.stream ops target limit h n vs) := by
  induction vs generalizing n with
  | nil => exact finish_iff ok target n
  | cons v vs ih =>
    intro h out t
    rw [walk]
    refine chain
      (g := fun c u => (ArrayRange.perform ops.range u (c.view target n limit)).bind fun written =>
        Outcome.bind written fun _ w =>
          if n + c.width ≤ limit then ArrayConcat.stream ops target limit w (n+c.width) vs
          else none)
      (select_iff ok n v) ?_
    intro c u a w
    refine chain
      (g := fun _ q => if n + c.width ≤ limit then
        ArrayConcat.stream ops target limit q (n+c.width) vs else none)
      (RangeSchedule.walk_iff ok.range (c.view target n limit)) ?_
    intro _ q b r
    dsimp only
    by_cases small : n + c.width ≤ limit
    · rw [ite_eq_left small,ite_eq_left small]
      exact ih (n+c.width)
    rw [ite_eq_right small,ite_eq_right small]
    exact Implements.blocked _

end JsProof.Flow.ConcatSchedule
