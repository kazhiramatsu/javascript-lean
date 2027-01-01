import FlowBindingDispatch

/-! Prove the original source judgment in both directions, including a
caught failure's writes, assertion count and ordered event history. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.BindingComposition
open Destructuring
open Flow (Runs)
open Flow.Effect (Implements)

def observe (expected : Error) (p : Code Unit) : Code Unit :=
  p.bind fun
    | .ok _ => .blocked "expected a binding exception"
    | .error actual => atomStep (checked (decide (actual = expected)))

theorem observation {p : Code Unit} {a : Action Unit} (e : Error)
    (hit : Exact machine p a) : Exact machine (observe e p) (observeFailure e a) := by
  intro s r t
  rw [observe, Runs.bind_iff, observeFailure]
  dsimp only
  constructor
  · rintro ⟨out,u,seen,more⟩
    rw [hit.mp seen]
    cases out with
    | error => exact (atomic _).mp more
    | ok => cases more
  · cases seen : a.run s with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨out,u⟩ := pair
      cases out with
      | error => exact fun h => ⟨_,_,hit.mpr seen,(atomic _).mpr h⟩
      | ok => intro bad; cases bad

def attemptSite (h : Bool) (p : Destructuring.Program) : Code Unit :=
  match p.expected with
  | none => site h p
  | some e => observe e (site h p)

theorem attempt_exact (h : Bool) (p : Destructuring.Program) :
    Exact machine (attemptSite h p) (attempt h p) := by
  rw [attemptSite,attempt]
  cases p.expected with
  | none => exact site_exact h p
  | some e => exact observation e (site_exact h p)

def program (h : Bool) (p : Destructuring.Program) : Code Unit :=
  next (sequence .setup p.setup) fun _ =>
    next (atomStep (publishHolder p.site)) fun _ =>
      next (attemptSite h p) fun _ =>
        next (atomStep leaveScope) fun _ =>
          sequence (.check h) p.after

theorem program_exact (h : Bool) (p : Destructuring.Program) :
    Exact machine (program h p) (run h p) := by
  rw [program,run]
  apply chain (sequence_exact setup_exact _)
  intro _
  apply chain (atomic _)
  intro _
  apply chain (attempt_exact _ _)
  intro _
  apply chain (atomic _)
  intro _
  exact sequence_exact (test_exact _) _

variable {helpers strict : Bool} {p : Destructuring.Program} {s t : State} {out : Reply}

def Evaluates (code : Code Unit) (s : State) (r : Reply) (t : State) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start code s) (Flow.VM.start (.done r) t)

theorem execute_iff :
    Evaluates (program helpers p) s out t ↔ (run helpers p).run s = some (out,t) :=
  Implements.trace (program_exact _ _)

theorem execution_iff :
    Evaluates (program helpers p) (entryState p) (.ok ()) t ↔ Execution helpers p t :=
  execute_iff.trans run_iff

theorem unique {u : State} {other : Reply}
    (left : Evaluates (program helpers p) s out t)
    (right : Evaluates (program helpers p) s other u) : out = other ∧ t = u :=
  Prod.mk.inj (Option.some.inj ((execute_iff.mp left).symm.trans (execute_iff.mp right)))

def Pass (helpers strict : Bool) (src : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict src ts ∧
    Destructuring.parse ts = some p ∧
    Evaluates (program helpers p) (entryState p) (.ok ()) t

theorem pass_iff {src : String} :
    Pass helpers strict src ↔ Destructuring.Pass helpers strict src := by
  constructor
  · rintro ⟨ts,p,t,scan,read,ok⟩
    exact ⟨ts,p,t,scan,read,execution_iff.mp ok⟩
  · rintro ⟨ts,p,t,scan,read,ok⟩
    exact ⟨ts,p,t,scan,read,execution_iff.mpr ok⟩

end JsProof.Test262.BindingComposition
