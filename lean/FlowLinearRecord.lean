import FlowSeries
import FlowLinearStore

/-!
A plan that appends one event per write and returns a result. Each cut
exposes the event list in the VM store before the remaining actions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Linear.Record

variable {E A : Type}

def emit (e : E) : Code (List E) Unit := .read fun es => .write (es ++ [e]) (.done ())

def notes (xs : List E) := Series.compile emit xs

theorem notes_eq (xs log : List E) :
    store (notes xs) log = some (log ++ xs) := by
  induction xs generalizing log with
  | nil => rw [List.append_nil]; rfl
  | cons x xs ih =>
    change store ((emit x).bind fun _ => notes xs) log = _
    rw [store_then]
    change store (notes xs) (log ++ [x]) = _
    rw [ih,List.append_assoc]; rfl

def record (xs : List E) (answer : A) : Code (List E) A :=
  (notes xs).bind fun _ => .done answer

theorem record_eq (xs log : List E) (a : A) :
    effect (record xs a) log = some (a,log ++ xs) := by
  rw [record,resume,notes_eq]; rfl

theorem next (xs log : List E) (k : Code (List E) A) :
    effect ((notes xs).bind fun _ => k) log = effect k (log ++ xs) := by
  rw [resume,notes_eq]; rfl

theorem cut (xs ys log : List E) :
    VM.Trace expansion (VM.start (notes (xs ++ ys)) log)
      (VM.start (notes ys) (log ++ xs)) := by
  induction xs generalizing log with
  | nil => rw [List.nil_append,List.append_nil]; exact .refl
  | cons x xs ih =>
    rw [List.cons_append]
    have step := ih (log ++ [x])
    rw [List.append_assoc] at step
    exact .next (d := VM.start (.write (log ++ [x]) (notes (xs ++ ys))) log) rfl
      (.next rfl step)

end JsProof.Flow.Linear.Record
