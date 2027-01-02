import FlowLegacyCallerQuery

/-!
The inner function may read the same caller again and call it,
either as a property reference or as a detached value. Re-entering
with false has no base case in the projected Script. Retain a pending
call in that branch, distinct from an accessor error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LegacyCallerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ArgumentProbes (activation arg fn invoke)
open LegacyCaller (Host Form Answer Role Receiver parseProgram check)
variable {host : Host} {strict helper : Bool} {p : Script} {s t : World}

inductive Status where
  | returned
  | typeError
  | pending

def frame (role : Role) : Code World Unit :=
  .read fun s => .write {s with stack := role::s.stack} (.done ())

def update (called : Bool) : Code World Status :=
  .read fun s => .write {s with called} (.done .returned)

def call (p : Script) (receiver : Receiver) : Code World Status :=
  .read fun s => .write {s with reentry := some receiver} <|
    (frame .outer).bind fun _ =>
      if p.supplied then update p.onReturn else .done .pending

def body (host : Host) (strict : Bool) (p : Script) : Code World Status :=
  (query host strict).bind fun first =>
    match first with
    | .typeError => .done .typeError
    | .absent => update p.fallback
    | .parent _ =>
      (query host strict).bind fun second =>
        match second with
        | .parent .outer => call p p.form.receiver
        | _ => .done .typeError

def enter (host : Host) (strict : Bool) (p : Script) : Code World Status :=
  (frame .inner).bind fun _ => body host strict p

def run (host : Host) (strict : Bool) (p : Script) : Code World Status :=
  (frame .outer).bind fun _ => enter host strict p

def initial (p : Script) : World := ⟨0,none,[],p.beginValue⟩

theorem enter_active (p : Script) (s : World) (tail : List Role)
    (inside : s.stack = .outer::tail) :
    effect (enter .active false p) s =
      some ((if p.supplied then .returned else .pending),
        ⟨s.reads + 2,some p.form.receiver,.outer::.inner::.outer::tail,
          if p.supplied then p.onReturn else s.called⟩) := by
  obtain ⟨n,prior,stack,called⟩ := s
  change stack = _ at inside
  subst stack
  cases p with
  | mk form seed fallback supplied answer => cases supplied <;> rfl

theorem strict_failure (host : Host) (p : Script) :
    Trace (run host true p) (initial p) .typeError ⟨0,none,[.inner,.outer],p.beginValue⟩ := by
  rw [Trace,trace_iff,run,sequence]
  rfl

theorem restricted (p : Script) :
    Trace (run .restricted false p) (initial p) .typeError
      ⟨1,none,[.inner,.outer],p.beginValue⟩ := by
  rw [Trace,trace_iff]; rfl

theorem missing (p : Script) :
    Trace (run .missing false p) (initial p) .returned
      ⟨1,none,[.inner,.outer],p.fallback⟩ := by
  rw [Trace,trace_iff]; rfl

theorem active (p : Script) :
    effect (run .active false p) (initial p) =
      some ((if p.supplied then .returned else .pending),
        ⟨2,some p.form.receiver,[.outer,.inner,.outer],
          if p.supplied then p.onReturn else p.beginValue⟩) :=
  enter_active p ⟨0,none,[.outer],p.beginValue⟩ [] rfl

end JsProof.Test262.LegacyCallerComposition
