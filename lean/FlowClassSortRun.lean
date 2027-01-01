import FlowClassSortRead

/-! Collection, stable arrangement and the write/delete schedule
    are separate phases. No getter is retried after a failed invocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.SortSchedule
open Objects
open Objects.ArraySort (Ops Request Entry Keyer)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : RangeSchedule.Methods S Q R} {ops : Ops S}

def scan (m : RangeSchedule.Methods S Q R) (p : Schedule) (k : Nat)
    (acc : List Objects.Value) : Nat → Code S Q R (List Objects.Value)
  | 0 => if k < p.length then .blocked "sort visit bound" else .done (.normal acc)
  | fuel+1 => if k < p.length then next (advance m p k acc) fun vs => scan m p (k+1) vs fuel
    else .done (.normal acc)

theorem scan_iff (ok : RangeSchedule.Models sys m ops.range) (p k acc fuel) :
    Implements sys (scan m p k acc fuel) (fun h => ArraySort.scan ops p h k acc fuel) := by
  induction fuel generalizing k acc with
  | zero =>
    intro h a t
    dsimp only [scan,ArraySort.scan]
    by_cases room : k < p.length
    · rw [ite_eq_left room,ite_eq_left room]
      exact Implements.blocked _
    rw [ite_eq_right room,ite_eq_right room]
    exact Implements.done _
  | succ fuel ih =>
    intro h a t
    dsimp only [scan,ArraySort.scan]
    by_cases room : k < p.length
    · rw [ite_eq_left room,ite_eq_left room]
      exact chain (advance_iff ok p k acc) fun vs => ih (k+1) vs
    rw [ite_eq_right room,ite_eq_right room]
    exact Implements.done _

def write (m : RangeSchedule.Methods S Q R) (p : Schedule) (ys : List Objects.Value) :
    Code S Q R Objects.Value :=
  Coercion.transform (RangeSchedule.walk m (ArraySort.script p ys))
    (Outcome.map fun _ => Objects.Value.object p.target)

def finish (m : RangeSchedule.Methods S Q R) (p : Schedule) (xs : List Objects.Value) :
    Code S Q R Objects.Value :=
  (RequestFree.embed (arrange p.key xs)).bind (write m p)

theorem finish_iff (ok : RangeSchedule.Models sys m ops.range) (p xs) :
    Implements sys (finish m p xs) (fun h => do
      let ys ← ArraySort.sorted p.key xs
      let out ← ArrayRange.perform ops.range h (ArraySort.script p ys)
      return Outcome.map (fun _ => Objects.Value.object p.target) out) := by
  intro h a t
  rw [finish,Runs.bind_iff]
  dsimp only
  have key {ys u} :
      Runs sys (RequestFree.embed (arrange p.key xs)) h ys u ↔
        ArraySort.sorted p.key xs = some ys ∧ u = h :=
    RequestFree.runs_iff.trans (VM.execution_iff.symm.trans (arranged h p.key xs).trace)
  have commit (ys) : Runs sys (write m p ys) h a t ↔
      (do let out ← ArrayRange.perform ops.range h (ArraySort.script p ys)
          return Outcome.map (fun _ => Objects.Value.object p.target) out) = some (a,t) := by
    rw [write,Coercion.transform,ObjectEffect.map
      (RangeSchedule.walk_iff ok (ArraySort.script p ys))]
    dsimp only
    cases ArrayRange.perform ops.range h (ArraySort.script p ys) <;> rfl
  constructor
  · rintro ⟨ys,u,order,put⟩
    obtain ⟨keys,rfl⟩ := key.mp order
    rw [keys]
    exact (commit ys).mp put
  · intro done
    obtain ⟨ys,order,put⟩ := Assign.bind_some_iff.mp done
    exact ⟨ys,h,key.mpr ⟨order,rfl⟩,(commit ys).mpr put⟩

def invoke (m : RangeSchedule.Methods S Q R) (ops : Ops S) (r : Request) (fuel : Nat) :
    Code S Q R Objects.Value :=
  next (prepare m ops r) fun p => next (scan m p 0 [] fuel) (finish m p)

theorem invoke_iff (ok : RangeSchedule.Models sys m ops.range) (r fuel) :
    Implements sys (invoke m ops r fuel) (fun h => ArraySort.invoke ops h r fuel) :=
  chain (prepare_iff ok r) fun p =>
    chain (scan_iff ok p 0 [] fuel) fun xs => finish_iff ok p xs

theorem trace_iff {e : Expansion (Heap S) Q R} (ok : RangeSchedule.Models (plain e) m ops.range)
    {r fuel h out t} :
    VM.Trace e (VM.start (invoke m ops r fuel) h) (VM.start (.done out) t) ↔
      ∃ work, ArraySort.Executes ops h r (out,t) work ∧ work ≤ fuel :=
  (Implements.trace (invoke_iff ok r fuel)).trans ArraySort.invoke_iff

end JsProof.Flow.SortSchedule
