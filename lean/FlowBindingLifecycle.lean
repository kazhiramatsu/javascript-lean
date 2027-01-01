import FlowAsyncBinding

/-! Bindings run before suspension. A synchronous failure returns straight
to the caller. Failure after the first request instead settles the next
promise, and its reactions still run. The trace retains every removed job. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.BindingLifecycle
open AsyncBinding (World Tag Main launched engine reported history)
open Destructuring (State)
open Flow (Runs Component)

def resume (p : AsyncBinding.Program) (h : Bool) : Code Jobs :=
  (dispatch (BindingComposition.body h p.call)).bind fun r =>
    .read fun w => .write (launched w.data r) drain

def program (p : AsyncBinding.Program) (h : Bool) : Code (Main × Jobs) :=
  (dispatch (create p)).bind fun
    | .error e => .done (.abrupt e,[])
    | .ok () => (resume p h).bind fun seen => .done (.normal,seen)

variable {p : AsyncBinding.Program} {h : Bool} {ready : State}
  {m : Main} {seen : Jobs} {z : World}

theorem resume_iff :
    Runs (machine p) (resume p h) (fresh ready) seen z ↔
      ∃ r d, (Destructuring.runBody h p.call).run ready = some (r,d) ∧
        Reactions.Runs (engine p) (launched d r) seen z := by
  rw [resume,Runs.bind_iff]
  constructor
  · rintro ⟨r,u,body,tail⟩
    obtain ⟨d,done,rfl⟩ := body_iff.mp body
    rw [Runs.read_iff,Runs.write_iff,jobs_iff] at tail
    exact ⟨_,_,done,tail⟩
  · rintro ⟨r,d,done,steps⟩
    exact ⟨r,_,body_iff.mpr ⟨_,done,rfl⟩,.read (.write (jobs_iff.mpr steps))⟩

def Executes (p : AsyncBinding.Program) (h : Bool) (m : Main) (seen : Jobs) (z : World) : Prop :=
  Flow.VM.Trace (expansion p) (Flow.VM.start (program p h) (initial p))
    (Flow.VM.start (.done (m,seen)) z)

theorem split :
    Executes p h m seen z ↔
      (∃ e d, p.start = some (.error e,d) ∧ m = .abrupt e ∧ seen = [] ∧ fresh d = z) ∨
      (∃ ready r d, p.start = some (.ok (),ready) ∧
        (Destructuring.runBody h p.call).run ready = some (r,d) ∧
        m = .normal ∧ Reactions.Runs (engine p) (launched d r) seen z) := by
  rw [Executes,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨r,u,create,rest⟩
    obtain ⟨s,start,rfl⟩ := start_iff.mp create
    cases r with
    | error e =>
      cases rest
      exact .inl ⟨e,s,start,rfl,rfl,rfl⟩
    | ok =>
      obtain ⟨jobs,w,steps,last⟩ := Runs.bind_iff.mp rest
      cases last
      obtain ⟨r,d,body,trace⟩ := resume_iff.mp steps
      exact .inr ⟨_,_,_,start,body,rfl,trace⟩
  · rintro (⟨e,d,start,rfl,rfl,rfl⟩|⟨s,r,d,start,body,rfl,trace⟩)
    · exact ⟨_,_,start_iff.mpr ⟨_,start,rfl⟩,.done⟩
    · refine ⟨_,_,start_iff.mpr ⟨_,start,rfl⟩,?_⟩
      exact Runs.bind_iff.mpr ⟨_,_,resume_iff.mpr ⟨_,_,body,trace⟩,.done⟩

theorem Executes.replay (ok : Executes p h m seen z) (budget : Nat) :
    p.run h budget = some (m,z) ↔ seen.length ≤ budget := by
  rcases split.mp ok with ⟨e,d,start,rfl,rfl,rfl⟩|⟨s,r,d,start,body,rfl,trace⟩
  · rw [AsyncBinding.synchronous_failure start h budget]
    exact ⟨fun _ => Nat.zero_le _,fun _ => rfl⟩
  · rw [AsyncBinding.resumed start body]
    have replay := (QueueComposition.executes_iff.mpr trace).budget budget
    rw [AsyncBinding.resume,← replay]
    cases (engine p).run (launched d r) budget with
    | none => constructor <;> intro bad <;> cases bad
    | some w =>
      constructor <;> intro ok <;> cases ok <;> rfl

theorem run_iff (budget : Nat) :
    p.run h budget = some (m,z) ↔ ∃ seen, Executes p h m seen z ∧ seen.length ≤ budget := by
  constructor
  · intro hit
    cases started : p.start with
    | none => rw [AsyncBinding.Program.run,started] at hit; cases hit
    | some pair =>
      obtain ⟨first,ready⟩ := pair
      cases first with
      | error e =>
        rw [AsyncBinding.synchronous_failure started] at hit
        cases hit
        exact ⟨[],split.mpr (.inl ⟨_,_,started,rfl,rfl,rfl⟩),Nat.zero_le _⟩
      | ok =>
        cases body : (Destructuring.runBody h p.call).run ready with
        | none =>
          rw [AsyncBinding.Program.run,started] at hit
          have no : AsyncBinding.first h p ready = none := by
            rw [AsyncBinding.first,body]
            rfl
          change (AsyncBinding.first h p ready >>= _) = _ at hit
          rw [no] at hit
          cases hit
        | some pair =>
          obtain ⟨result,d⟩ := pair
          rw [AsyncBinding.resumed started body,AsyncBinding.resume] at hit
          cases run : (engine p).run (launched d result) budget with
          | none => rw [run] at hit; cases hit
          | some final =>
            rw [run] at hit
            cases hit
            obtain ⟨jobs,steps,size⟩ := Reactions.Engine.sound run
            exact ⟨jobs,split.mpr (.inr ⟨_,_,_,started,body,rfl,steps⟩),size⟩
  · rintro ⟨_,ok,len⟩
    exact (ok.replay _).mpr len

theorem synchronous {e : Destructuring.Error} {d : State}
    (bad : p.start = some (.error e,d)) :
    Executes p h (.abrupt e) [] (fresh d) :=
  split.mpr (.inl ⟨_,_,bad,rfl,rfl,rfl⟩)

theorem rejected {e : Destructuring.Error} {d : State}
    (start : p.start = some (.ok (),ready))
    (bad : (Destructuring.runBody h p.call).run ready = some (.error e,d))
    (ran : Executes p h m seen z) :
    m = .normal ∧ Reactions.Runs (engine p) (launched d (.error e)) seen z := by
  rcases split.mp ran with ⟨_,_,first,_⟩|⟨_,_,_,first,body,ok,jobs⟩
  · cases start.symm.trans first
  · cases start.symm.trans first
    cases bad.symm.trans body
    exact ⟨ok,jobs⟩

end JsProof.Test262.BindingLifecycle
