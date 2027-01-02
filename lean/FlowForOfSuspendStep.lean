import FlowForOfCursor
import Test262ForOfSuspendMachine

/-!
A suspension keeps the already bound value, pending outer inputs and
remaining delegated values distinct. The counters change at entry, exit
and final completion. A delegated yield only advances its own cursor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfSuspendComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf (Scalar Pull Cursor)
open ForOf.Suspend (Marks Place Event Control)
abbrev World := ForOf.Suspend.State
abbrev Script := ForOf.Suspend.Code
variable {p : Script} {s t : World} {out : Pull}

def events (xs : List Event) : Code World Unit :=
  .read fun s => .write {s with trace := s.trace ++ xs} (.done ())

def record (f : Marks → Marks) : Code World Unit :=
  .read fun s => .write {s with marks := f s.marks} (.done ())

def park (x : Scalar) (outer inner : List Scalar) (v : Scalar) : Code World Pull :=
  .read fun s => .write {s with status := .suspended x outer inner} (.done (.item v))

def enter (p : Script) : List Scalar → Code World Pull
  | [] => (events [.pull,.finish]).bind fun _ =>
      (record fun m => m.finish p.place).bind fun _ =>
      .read fun s => .write {s with status := .completed} (.done .done)
  | x::xs => (events [.pull,.bind x]).bind fun _ =>
      (events (ForOf.Suspend.entry p.place)).bind fun _ =>
      (events [.enter]).bind fun _ =>
      (record Marks.enter).bind fun _ =>
      (events (if p.star then [.delegate] else [])).bind fun _ =>
      (events [.suspend p.before]).bind fun _ => park x xs p.more p.before

theorem enter_eq (p : Script) (xs : List Scalar) (s : World) :
    effect (enter p xs) s = some (ForOf.Suspend.openRound p s.marks s.trace xs) := by
  cases xs <;> rfl

def resume (p : Script) : Code World Pull :=
  .read fun s => match s.status with
    | .ready xs => enter p xs
    | .completed => .done .done
    | .suspended x outer (v::inner) =>
      (events [.resume,.delegate,.suspend v]).bind fun _ => park x outer inner v
    | .suspended _ outer [] =>
      (events [.resume]).bind fun _ =>
      (events (if p.star then [.delegate] else [])).bind fun _ =>
      (events (ForOf.Suspend.exitEvents p.place)).bind fun _ =>
      (record fun m => m.leave p.place).bind fun _ => enter p outer

theorem resume_eq (p : Script) (s : World) :
    effect (resume p) s = some (ForOf.Suspend.resume p s) := by
  obtain ⟨status,m,tr⟩ := s
  cases status with
  | ready xs => exact enter_eq p xs _
  | completed => rfl
  | suspended x xs ys =>
    cases ys with
    | nil => exact enter_eq p xs _
    | cons => rfl

theorem resume_iff :
    Trace (resume p) s out t ↔ ForOf.Suspend.resume p s = (out,t) := by
  rw [Trace,trace_iff,resume_eq,Option.some.injEq]

theorem delegated (p : Script) (x : Scalar) (xs : List Scalar) (v : Scalar)
    (ys : List Scalar) (marks : Marks) (tr : List Event) :
    let prior : World := ⟨.suspended x xs (v::ys),marks,tr⟩
    let after : World := ⟨.suspended x xs ys,marks,tr ++ [.resume,.delegate,.suspend v]⟩
    let cursor := fun ws => Cursor.mk .suspended ⟨ws,none,false⟩ 1 0 0
    Trace (resume p) prior (.item v) after ∧
      Trace ForOfComposition.pull (cursor (v::ys)) (.item v) (cursor ys) :=
  ⟨resume_iff.mpr rfl,trace_iff.mpr (ForOfComposition.pull_eq _)⟩

end JsProof.Test262.ForOfSuspendComposition
