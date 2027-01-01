import FlowMetadataCheck

/-!
Compile one function-metadata command. The first action evaluates its
source expression, retaining all allocations. A second action installs the
binding or writes through its destination. A comparison and a completed
descriptor probe each append just one event.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionMetadataComposition
open Values Objects FunctionMetadata
open Classes (Memory)

abbrev Code := Flow.Plan State Command Unit
abbrev Runtime := Flow.System State Command Unit

def heap : Flow.Component Store Empty Unit State Command Unit where
  view := State.h
  put s h := {s with h}
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send := Empty.elim
  pack := id
  unpack := some
  roundtrip _ := rfl

theorem fits (sys : Runtime) : heap.Fits isolated sys :=
  ⟨fun q => (nomatch q), fun q => nomatch q⟩

def commit (before : State) (put : State → Option State) : Code Unit :=
  .read fun s => match put s with
    | some t => .write (carry before t) (.done ())
    | none => .blocked "invalid binding or assignment"

def update (eval : State → Option (JSVal × State)) (put : JSVal → State → Option State) :
    Code Unit :=
  .read fun before =>
    (Flow.Plan.action eval "invalid initializer").bind fun v => commit before (put v)

def observe (before : State) (call : Calls Memory) (q : Request) : JSVal → Code Unit
  | .object i =>
    (heap.lift id (check call i q)).bind fun old =>
      .read fun s => .write (record (carry before s) s.h q old) (.done ())
  | _ => .blocked "expected a property holder"

def lower (call : Calls Memory) : Command → Code Unit
  | .declare kind name none => .read fun s => commit s (fun u => u.bind kind name .undef)
  | .declare kind name (some e) =>
    update (fun s => e.eval s (ascii name)) (fun v s => s.bind kind name v)
  | .assign dest rhs =>
    update (fun s => rhs.eval s dest.hint) (fun v s => dest.write s v)
  | .compare style p expected =>
    .read fun before =>
      (Flow.Plan.action (fun s => p.eval s []) "invalid comparison").bind fun v =>
        if v = textValue expected then .blocked "expected unequal values" else
          .read fun s => .write ((carry before s).emit (.different style v expected)) (.done ())
  | .verify target q =>
    .read fun before =>
      (Flow.Plan.action (fun s => target.eval s []) "invalid target").bind
        (observe before call q)

variable {call : Calls Memory} {sys : Runtime} {s t before : State} {v : JSVal}
  {q : Request} {c : Command}

theorem commit_iff {put : State → Option State} :
    Flow.Runs sys (commit before put) s () t ↔
      ∃ after, put s = some after ∧ carry before after = t := by
  rw [commit,Flow.Runs.read_iff]
  cases put s with
  | none =>
    exact ⟨fun h => (by cases h),fun ⟨_,h,_⟩ => by cases h⟩
  | some u =>
    constructor
    · intro h
      cases h with
      | write ok => cases ok; exact ⟨_,rfl,rfl⟩
    · rintro ⟨_,h,rfl⟩
      cases h
      exact .write .done

theorem update_iff {eval : State → Option (JSVal × State)} {put : JSVal → State → Option State} :
    Flow.Runs sys (update eval put) s () t ↔
      ∃ after, (eval s >>= fun (v,u) => put v u) = some after ∧ carry s after = t := by
  rw [update,Flow.Runs.read_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨v,u,ran,endState⟩
    rw [Flow.Runs.action_iff] at ran
    rw [ran]
    exact commit_iff.mp endState
  · rintro ⟨after,ok,rfl⟩
    obtain ⟨⟨v,u⟩,ran,put⟩ := splitBind ok
    exact ⟨v,u,Flow.Runs.action_iff.mpr ran,commit_iff.mpr ⟨_,put,rfl⟩⟩

theorem observe_iff :
    Flow.Runs sys (observe before call q v) s () t ↔
      ∃ i old h, v = .object i ∧ Inspected s.h i q old h ∧
        record (carry before s) h q old = t := by
  cases v with
  | primitive | symbol =>
    exact ⟨fun h => (by cases h),fun ⟨_,_,_,h,_⟩ => by cases h⟩
  | object i =>
    rw [observe,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨old,after,probe,report⟩
      obtain ⟨seen,h,run,rfl,rfl⟩ := ((fits sys).iff id).mp probe
      rw [Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff] at report
      exact ⟨i,seen,h,rfl,check_iff.mp run,report.2⟩
    · rintro ⟨j,old,h,same,seen,rfl⟩
      cases same
      exact ⟨old,_,(fits sys).forward id (check_iff.mpr seen) rfl,.read (.write .done)⟩

theorem step_iff : Flow.Runs sys (lower call c) s () t ↔ Transition s c t := by
  cases c with
  | declare k x init =>
    cases init
    · rw [lower,Flow.Runs.read_iff,commit_iff]
      constructor
      · rintro ⟨_,ok,rfl⟩; exact .declare ok
      · intro h; cases h with | declare ok => exact ⟨_,ok,rfl⟩
    rw [lower,update_iff]
    constructor
    · rintro ⟨_,ok,rfl⟩; exact .declare ok
    · intro h; cases h with | declare ok => exact ⟨_,ok,rfl⟩
  | assign dest rhs =>
    rw [lower,update_iff]
    constructor
    · rintro ⟨_,ok,rfl⟩; exact .assign ok
    · intro h; cases h with | assign ok => exact ⟨_,ok,rfl⟩
  | compare style p expected =>
    rw [lower,Flow.Runs.read_iff,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨v,u,ran,seen⟩
      split at seen
      · cases seen
      · rename_i ne
        rw [Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff] at seen
        cases seen.2
        exact .compare (Flow.Runs.action_iff.mp ran) ne
    · intro h
      cases h with
      | compare ok ne =>
        refine ⟨_,_,Flow.Runs.action_iff.mpr ok,?_⟩
        rw [ite_eq_right ne]
        exact .read (.write .done)
  | verify target spec =>
    rw [lower,Flow.Runs.read_iff,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨_,_,ran,seen⟩
      obtain ⟨_,_,_,rfl,ok,rfl⟩ := observe_iff.mp seen
      exact .verify (Flow.Runs.action_iff.mp ran) ok
    · intro h
      cases h with
      | verify ok seen =>
        exact ⟨_,_,Flow.Runs.action_iff.mpr ok,observe_iff.mpr ⟨_,_,_,rfl,seen,rfl⟩⟩

end JsProof.Test262.FunctionMetadataComposition
