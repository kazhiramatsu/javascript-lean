import FlowClassicForContinueRead
import Test262ClassicForContinueInner

/-!
A continue aimed at the enclosing loop escapes before inner cloning or
increment. A restart archives the prior j cell before resetting j to zero.
A pair callback captures the active addresses without invoking either.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForContinueComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff finishAt finish_iff within within_iff)
open ForOf (Exit Fault Scalar)
open ForOf.Lexical (Closure num)
open ClassicForContinue (Index Callback digits)
open Values (Datum)
variable {s t : World}


open ClassicForContinue (inner nested)

def copy (view : World → Index) (save : World → Index → World) : Code World (Except Fault Unit) :=
  .read fun s =>
    let x := view s
    (isolate x.cell LexicalMemory.copy).bind fun pair =>
      .write (save s ⟨pair.2.history,x.value⟩) (.done (.ok ()))

def change (x : Index) (value : Nat) (save : World → Index → World) :
    Code World (Except Fault Unit) :=
  .read fun s => (isolate x.cell (LexicalMemory.write (num value))).bind fun pair =>
    .write (save s ⟨pair.2.history,value⟩) (.done (.ok ()))

def saveI (s : World) (v : Index) := {s with i := v}
def saveJ (s : World) (v : Index) := {s with j := v}

def push (make : World → Callback) : Code World Scalar :=
  .read fun s => .write {s with callbacks := s.callbacks ++ [make s]} (
    .read fun t => .done (.num t.callbacks.length))

theorem push_eq (make : World → Callback) (s : World) :
    effect (push make) s = some (.num (s.callbacks.length+1),ClassicForContinue.push s (make s)) := by
  rw [push,effect,effect,effect,List.length_append];rfl

def row : Code World Exit :=
  .read fun s => if s.i.value < s.j.value then .done (.next (some "outer") (some .undef))
    else (push (fun w => .pair w.i.cell.capture w.j.cell.capture)).bind fun v =>
      .done (.normal (some v))

theorem row_eq (s : World) :
    effect row s = some (ClassicForContinue.innerBody s) := by
  rw [row,effect,ClassicForContinue.innerBody]
  by_cases earlier : s.i.value < s.j.value
  · rw [ite_eq_left earlier,ite_eq_left earlier];rfl
  · rw [ite_eq_right earlier,ite_eq_right earlier,sequence,push_eq];rfl

def machine (limit : Nat) : Actions World where
  init := .read fun s => change s.j.copy 0 saveJ
  copy := copy ClassicForContinue.State.j saveJ
  test := .read fun s => .done (.ok (.primitive (.flag (decide (0 < limit-s.j.value)))))
  body := row
  increment := .read fun s => change s.j (s.j.value+1) saveJ

theorem model (limit : Nat) : Models (machine limit) (inner limit).loop :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,row_eq,fun _ => rfl⟩

def statement (limit : Nat) : Code World Exit :=
  (within (machine limit) [] (limit+1)).bind fun r => .done r.2.finish

theorem ranks (limit : Nat) (s : World) :
    ∃ n r, n ≤ limit+1 ∧ Execution (machine limit) [] n s r ∧ r.statement = nested limit s := by
  obtain ⟨n,r,le,ran,eq⟩ := ClassicForContinue.nested_execution limit s
  exact ⟨n,r,le,(execution_iff (model limit)).mpr ran,eq⟩

theorem statement_eq (limit : Nat) (s : World) :
    effect (statement limit) s = some (nested limit s) := by
  obtain ⟨n,r,le,ran,eq⟩ := ranks limit s
  rw [statement,sequence,trace_iff.mp (within_iff.mpr ⟨n,le,ran⟩),← eq]
  rfl

end JsProof.Test262.ClassicForContinueComposition
