import FlowDynamicArgumentSend
import Test262DynamicArgumentRun

/-!
Requests and dependencies are consumed in lockstep, without truncation.
At a source boundary the environment, pending observers, promise table,
allocation counter and job queue all flow to the next request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicArgumentComposition
open DynamicArgument
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (Code effect fetch insist machine expansion isolate)
open Flow (Runs)

def request (caller : String) (strict : Bool) (seg : Segment) (dep : Modules.File) :
    Code Context Unit :=
  (acquire strict seg).bind fun pair =>
    (suspend dep pair.1 pair.2).bind fun _ => respond caller dep seg pair.2

theorem request_eq (caller : String) (strict : Bool) (seg : Segment) (dep : Modules.File)
    (s : Context) : effect (request caller strict seg dep) s =
      (advance caller strict s seg dep).map (Prod.mk ()) := by
  rw [request,Flow.Linear.sequence,acquire_eq,advance]
  rcases seg.query.prepare (patch s.env seg.patch) strict with _|⟨p,env'⟩
  · rfl
  · dsimp only [Pure.pure,Bind.bind,Option.bind]
    rcases operand s.jobs p with _|⟨raw,m⟩
    · rfl
    · dsimp only [Pure.pure,Bind.bind,Option.bind]
      rw [Flow.Linear.sequence,suspend_eq]
      dsimp only [Pure.pure,Bind.bind,Option.bind]
      rcases toSpecifier env' raw with _|text
      · rfl
      · dsimp only
        cases decide (Modules.Parse.ascii text = some dep.name) with
        | false => rfl
        | true =>
          dsimp only [guard,ite_true,Pure.pure,Bind.bind,Option.bind]
          rcases waitFor (allocate m) m.pool.fresh with _|sub
          · rfl
          · dsimp only
            cases paused sub.pool m.pool.fresh with
            | false => rfl
            | true =>
              change effect (respond caller dep seg m.pool.fresh) ⟨env',sub⟩ = _
              rw [respond_eq]
              dsimp only [guard,ite_true,Pure.pure,Bind.bind,Option.bind]
              rcases load caller dep with _|ns
              · rfl
              · dsimp only
                rcases deliver sub m.pool.fresh with _|resumed
                · rfl
                · dsimp only
                  cases seg.first.agrees ns && seg.second.agrees ns <;> rfl

variable {caller : String} {strict : Bool} {seg : Segment} {dep : Modules.File}
  {s t : Context} {xs ys : List Segment} {fs gs : List Modules.File}

theorem request_iff : Runs machine (request caller strict seg dep) s () t ↔
    advance caller strict s seg dep = some t :=
  ModuleLocals.exact_step (request_eq caller strict seg dep s)

theorem boundary (run : Runs machine (request caller strict seg dep) s () t) :
    ∃ raw i allocatedState pausedState,
      Runs machine (acquire strict seg) s (raw,i) allocatedState ∧
      Runs machine (suspend dep raw i) allocatedState () pausedState ∧
      pausedState.jobs.pool.queue = [] ∧
      pausedState.jobs.pool.lookup i = some (.pending [.resumeNamespace]) ∧
      Runs machine (respond caller dep seg i) pausedState () t := by
  rw [request,Flow.Runs.bind_iff] at run
  obtain ⟨⟨raw,i⟩,a,e,run⟩ := run
  obtain ⟨⟨⟩,b,waiting,last⟩ := Flow.Runs.bind_iff.mp run
  have quiet := sent waiting
  exact ⟨raw,i,a,b,e,waiting,quiet.2.1,quiet.2.2.1,last⟩

def chain (caller : String) (strict : Bool) :
    List Segment → List Modules.File → Code Context Unit
  | [],[] => .done ()
  | seg :: more,dep :: deps =>
      (request caller strict seg dep).bind fun _ => chain caller strict more deps
  | _,_ => .blocked "unmatched request or dependency"

def Trace (caller : String) (strict : Bool) (s : Context) (xs : List Segment)
    (deps : List Modules.File) (t : Context) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (chain caller strict xs deps) s)
    (Flow.VM.start (.done ()) t)

theorem chain_eq (caller : String) (strict : Bool) (xs : List Segment)
    (fs : List Modules.File) (s : Context) :
    effect (chain caller strict xs fs) s = (execute caller strict s xs fs).map (Prod.mk ()) := by
  induction xs generalizing s fs with
  | nil => cases fs <;> rfl
  | cons seg more ih =>
    cases fs with
    | nil => rfl
    | cons dep deps =>
      rw [chain,Flow.Linear.sequence,request_eq,execute]
      rcases advance caller strict s seg dep with _|u
      · rfl
      · exact ih deps u

theorem trace_iff : Trace caller strict s xs fs t ↔ Executes caller strict s xs fs t :=
  Flow.VM.execution_iff.trans <|
    (ModuleLocals.exact_step (chain_eq caller strict xs fs s)).trans executes_iff

theorem append (length : xs.length = fs.length) :
    Trace caller strict s (xs ++ ys) (fs ++ gs) t ↔
      ∃ mid, Trace caller strict s xs fs mid ∧ Trace caller strict mid ys gs t := by
  induction xs generalizing s fs with
  | nil =>
    cases fs with
    | cons => cases length
    | nil =>
      constructor
      · exact fun run => ⟨s,trace_iff.mpr .stop,run⟩
      · rintro ⟨_,a,b⟩; cases trace_iff.mp a; exact b
  | cons x xs ih =>
    cases fs with
    | nil => cases length
    | cons f fs =>
      constructor
      · intro run
        cases trace_iff.mp run with
        | step a b tail =>
          obtain ⟨mid,left,right⟩ :=
            (ih (Nat.succ.inj length)).mp (trace_iff.mpr tail)
          exact ⟨mid,trace_iff.mpr (.step a b (trace_iff.mp left)),right⟩
      · rintro ⟨mid,left,right⟩
        cases trace_iff.mp left with
        | step a b tail =>
          exact trace_iff.mpr (.step a b (trace_iff.mp
            ((ih (Nat.succ.inj length)).mpr ⟨mid,trace_iff.mpr tail,right⟩)))

end JsProof.Test262.DynamicArgumentComposition
