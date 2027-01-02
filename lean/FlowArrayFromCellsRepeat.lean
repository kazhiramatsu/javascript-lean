import FlowArrayFromCellsObserve
import FlowArrayFromCellsMap

/-! Repeat on the next array-like source with the first call's heap.
Require dense undefined properties before map. The final array must
also satisfy the stated length and every indexed comparison. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCellsComposition
open Flow.Linear (Code effect machine fetch insist require sequence isolate)
open Flow (Runs)
open Objects (ObjectId Key Calls)
open Values (Datum)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorCells
open GeneratorMeta (V key)
variable {p : IteratorCells.Program} {h t : Memory} {out : IteratorCells.End}
  {i j n : Nat} {v : Datum} {ys : Elements}
open Flow.Linear.Query (eval then_iff require_iff)

def conforms (h : Memory) (i : Nat) : IteratorCells.Program → Code Unit Unit
  | .direct s len xs => check h i s len xs
  | .delete .. => compare h i Id.expected Id.expected
  | .boxed _ n _ kind =>
    insist (decide (kind = Assignments.ascii "object" ∧
      h.extra.wrapped = some (i,ArrayFrom.index n))) (compare h i Id.control i)
  | .missing n xs .. => (lengthAndElements h i n xs).bind fun _ => dense h i n
  | .failed _ => .blocked "mapper failure expected"

theorem conforms_iff : eval (conforms h i p) = some () ↔ normalize h i p = true := by
  cases p with
  | direct => exact check_iff
  | delete => exact compare_iff
  | boxed => rw [conforms,require_iff,compare_iff,normalize,Bool.and_eq_true]
  | missing => rw [conforms,then_iff,lengthAndElements_iff,dense_iff,normalize,Bool.and_eq_true]
  | failed => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩

theorem as_guard {x : Code Unit Unit} {b : Bool}
    (ok : eval x = some () ↔ b = true) : eval x = guard b := by
  cases b with
  | true => exact ok.mpr rfl
  | false =>
    cases ran : eval x with
    | none => rfl
    | some u => cases u; cases ok.mp ran

def mapped (h : Memory) (i : ObjectId) (v : Datum) : Code Unit (ObjectId × Memory) :=
  isolate h (map i v)

theorem mapped_eq (h : Memory) (i : ObjectId) (v : Datum) :
    eval (mapped h i v) = applyMap h i v := by
  rw [mapped,Flow.Linear.Query.run]
  cases ran : effect (map i v) h with
  | some pair =>
    obtain ⟨j,t⟩ := pair
    exact (map_iff.mp (Flow.Linear.runs_iff.mpr ran)).symm
  | none =>
    cases old : applyMap h i v with
    | none => rfl
    | some pair =>
      obtain ⟨j,t⟩ := pair
      have hit := Flow.Linear.runs_iff.mp (map_iff.mpr old)
      rw [ran] at hit
      cases hit

def second (h : Memory) (n : Nat) (v : Datum) (ys : Elements) : Code Unit Memory :=
  (Flow.FromPlan.attempt (port invoke false) (context Id.repeated false) (ops invoke false)
    64 h).bind fun out =>
    match out.phase,out.status with
    | .complete,.normal (.object j) =>
      (insist (!out.heap.extra.bad) (dense out.heap j n)).bind fun _ =>
      (mapped out.heap j v).bind fun result =>
      (insist (!result.2.extra.bad) (lengthAndElements result.2 result.1 n ys)).bind
        fun _ => .done result.2
    | _,_ => .blocked "second copy failed"

theorem second_eq (h : Memory) (n : Nat) (v : Datum) (ys : Elements) :
    eval (second h n v ys) = repeatMap h n v ys := by
  rw [second,Flow.Linear.Query.bind,repeatMap]
  have equal : eval (Flow.FromPlan.attempt (port invoke false) (context Id.repeated false)
      (ops invoke false) 64 h) = again h := by
    apply Option.ext
    intro out
    rw [← Flow.Linear.Query.trace,Flow.VM.execution_iff]
    exact Flow.FromPlan.attempt_iff (models invoke false)
  rw [equal]
  apply Flow.Linear.continue_eq
  rintro ⟨phase,status,u⟩
  cases phase <;> try rfl
  cases status with
  | normal x =>
    cases x with
    | object j =>
      have first : eval (insist (!u.extra.bad) (dense u j n)) = guard (!u.extra.bad && filled u j n) :=
        as_guard (by rw [require_iff,dense_iff,Bool.and_eq_true])
      dsimp only
      rw [Flow.Linear.Query.bind,first]
      apply Flow.Linear.continue_eq
      intro
      rw [Flow.Linear.Query.bind,mapped_eq]
      apply Flow.Linear.continue_eq
      rintro ⟨k,t⟩
      have last : eval (insist (!t.extra.bad) (lengthAndElements t k n ys)) =
          guard (!t.extra.bad && atLength t k n ys) :=
        as_guard (by rw [require_iff,lengthAndElements_iff,Bool.and_eq_true])
      rw [Flow.Linear.Query.bind,last]
      rfl
    | _ => rfl
  | _ => rfl

end JsProof.Test262.IteratorCellsComposition
