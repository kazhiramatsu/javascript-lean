import FlowForOfResultAccess
import Test262ForOfResultCache

/-!
Fetch next once when creating the iterator record. Later calls consult
only the captured method and live state, even after an assertion installs
a throwing getter. Update the bound variable before entering the body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfResultComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf (Exit Pull Scalar Final Fault)
open ForOf.ResultAccess (Access Operand Event Shape Slot Base flag)
open ForOf.ResultAccess (Method Trial Command Expect)
open ForOfComposition (Actions Models Execution)
abbrev World := ForOf.ResultAccess.State
variable {s t : World}


def load : Code World (Except Fault Method) :=
  .read fun w =>
    match w.slot with
    | .own m => .write (w.log (.fetchNext .direct)) (.done (.ok m))
    | .forwarded m => .write (w.log (.fetchNext .trap)) (.done (.ok m))
    | .getter m => .write (w.log (.fetchNext .getter)) (
        .read fun u => .write {u with loads := u.loads+1} (.done (.ok m)))
    | .trap err => .write (w.log (.fetchNext .getter)) (.done (.error err))

theorem load_eq (s : World) :
    effect load s = some (ForOf.ResultAccess.load s) := by
  rw [load,effect,ForOf.ResultAccess.load.eq_def]
  cases s.slot <;> rfl

def invoke (m : Method) : Code World Shape :=
  .read fun s => .write (s.log .callNext) (
    .read fun w =>
      match m with
      | .shift => .write {w with next := ForOf.ResultAccess.final} (.done w.next)
      | .conditional value =>
        if w.i = 0 then .done (.ordinary (.data (flag false)) (.data value))
        else .done (.ordinary (.data (flag true)) .absent))

theorem invoke_eq (m : Method) (s : World) :
    effect (invoke m) s = some (ForOf.ResultAccess.result m s) := by
  cases m with
  | shift => rfl
  | conditional v =>
    obtain ⟨slot,shape,x,i,loads,trace,values⟩ := s
    cases i <;> rfl

def call (m : Method) : Code World Pull :=
  (invoke m).bind fun shape => .read fun w =>
    (isolate w.trace (extract shape)).bind fun p => .write {w with trace := p.2} (.done p.1)

theorem call_eq (m : Method) (s : World) :
    effect (call m) s = some (ForOf.ResultAccess.call m s) := by
  rw [call,sequence,invoke_eq]
  dsimp only [Bind.bind,Option.bind,effect]
  rw [sequence,isolate_eq,extract_eq];rfl

theorem cached (m : Method) (s : World) (e : Fault) :
    let altered := ForOf.ResultAccess.replace (some e) s
    ∃ value t u, Trace (call m) s value t ∧ Trace (call m) altered value u ∧
      u.loads = s.loads ∧ Trace load altered (.error e) (altered.log (.fetchNext .getter)) := by
  obtain ⟨same,loads,_⟩ := ForOf.ResultAccess.captured m s e
  refine ⟨(ForOf.ResultAccess.call m s).1,(ForOf.ResultAccess.call m s).2,
    (ForOf.ResultAccess.call m (ForOf.ResultAccess.replace (some e) s)).2,
    trace_iff.mpr (call_eq m s),?_,loads,trace_iff.mpr rfl⟩
  rw [Trace,trace_iff,call_eq,← same]

def bump : Code World Exit :=
  .read fun s => .write {s with i := s.i+1} (.done (.normal (some (.num s.i))))

def replace : Option Fault → Code World Unit
  | none => .done ()
  | some err => .read fun s => .write {s.log .redefine with slot := .trap err} (.done ())

def act (v : Scalar) : Command → Code World Exit
  | .empty => .done ForOf.blank
  | .fail err => .done (.raised err)
  | .count => bump
  | .compare n change => .read fun s => .write {s with values := s.values ++ [v]} (
      if Harness.same v.datum (Completions.Scalar.num n).datum then
        (replace change).bind fun _ => bump
      else .done (.raised (.test none)))

def body (cmd : Command) (v : Scalar) : Code World Exit :=
  .read fun s => .write {s.log (.assign v) with x := v} (act v cmd)

theorem body_eq (cmd : Command) (v : Scalar) (s : World) :
    effect (body cmd v) s = some (ForOf.ResultAccess.body cmd v s) := by
  cases cmd with
  | compare n change =>
    rw [body,effect,effect,act,effect,effect,ForOf.ResultAccess.body.eq_def]
    dsimp only
    cases Harness.same v.datum (Completions.Scalar.num n).datum <;> cases change <;> rfl
  | _ => rfl

def machine (m : Method) (cmd : Command) : Actions World where
  pull := call m
  body := body cmd
  cleanup := {
    get := .read fun s => .write (s.log .getReturn) (.done .absent)
    call := .done (.thrown .typeError) }

theorem model (m : Method) (cmd : Command) :
    Models (machine m cmd) (ForOf.ResultAccess.engine m cmd) :=
  ⟨call_eq m,body_eq cmd,fun _ => rfl,fun _ => rfl⟩

end JsProof.Test262.ForOfResultComposition
