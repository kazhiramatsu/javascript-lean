import FlowAsyncRejectBranch

/-! For the synchronous array the rejecting capability already exists
    when the generator is entered. The other producers create their
    rejecting capability during the request. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncRejectComposition
open AsyncDelegate (Frame Client Machine Step Store Turn Moves)
open AsyncReject (Link Listener reason retry)
open AsyncDelegateComposition (World System Code expansion)
open Flow (Runs)

open AsyncDelegate (Command Assertion select enter recheck)
open AsyncDelegateComposition (issue issue_iff issue_append pureStep pure_iff)
variable {sys : System} {s : Machine} {h : Store} {w v : World}
  {p : AsyncReject.Program} {f : Frame}

def beforeEntry : AsyncReject.Source → List Command
  | .via .array _ => [.alloc,.settle 0 (.rejected reason)]
  | _ => []

def afterEntry : AsyncReject.Source → List Command
  | .via .array _ => [.alloc,.alloc]
  | src => src.prepare reason

theorem prepared (src : AsyncReject.Source) :
    beforeEntry src ++ afterEntry src = src.prepare reason := by
  cases src with
  | via p => cases p <;> rfl
  | _ => rfl

def entry (p : AsyncReject.Program) : Code Frame :=
  (pureStep (select p.form)).bind fun selection =>
    pureStep (enter ⟨selection,0,.suspendedStart⟩)

theorem entry_iff : Runs sys (entry p) v f w ↔ AsyncReject.running p = some f ∧ v = w := by
  rw [entry,Runs.bind_iff,AsyncReject.running,AsyncDelegate.selected]
  constructor
  · rintro ⟨selected,_,first,second⟩
    obtain ⟨same,rfl⟩ := pure_iff.mp first
    cases same
    exact pure_iff.mp second
  · intro h
    exact ⟨_,_,pure_iff.mpr ⟨rfl,rfl⟩,pure_iff.mpr h⟩

def activate (p : AsyncReject.Program) : Code Frame :=
  (issue (beforeEntry p.source)).bind fun _ =>
    (entry p).bind fun frame =>
      (issue (afterEntry p.source ++ p.source.register)).bind fun _ => .done frame

theorem activate_iff :
    Runs sys (activate p) v f w ↔ AsyncReject.running p = some f ∧
      Runs sys (issue (p.source.prepare reason ++ p.source.register)) v () w := by
  rw [activate,Runs.bind_iff,← prepared,List.append_assoc,issue_append]
  constructor
  · rintro ⟨_,u,first,rest⟩
    obtain ⟨frame,t,called,next⟩ := Runs.bind_iff.mp rest
    obtain ⟨created,rfl⟩ := entry_iff.mp called
    obtain ⟨_,_,last,done⟩ := Runs.bind_iff.mp next
    cases done
    exact ⟨created,u,first,last⟩
  · rintro ⟨created,u,first,last⟩
    exact ⟨(),u,first,Runs.bind_iff.mpr ⟨f,u,entry_iff.mpr ⟨created,rfl⟩,
      Runs.bind_iff.mpr ⟨(),_,last,.done⟩⟩⟩

def initial (h : Store) : World := ⟨h,⟨none,{}⟩,[]⟩

def start (p : AsyncReject.Program) : Code (Frame × Machine) :=
  (activate p).bind fun f =>
    check (Assertion.counter f.count p.expectedCount).holds <|
      check (recheck p.form f.selected.checked) <|
        .read fun w => .done (f,w.machine)

theorem start_iff : Runs sys (start p) (initial h) (f,s) w ↔
    AsyncReject.running p = some f ∧ AsyncReject.sync p f = true ∧
    AsyncReject.launch p.source reason = some s ∧ w = ⟨h,s,[]⟩ := by
  rw [start,Runs.bind_iff,AsyncReject.sync,Bool.and_eq_true,AsyncReject.launch]
  constructor
  · rintro ⟨frame,u,begin,rest⟩
    obtain ⟨called,run⟩ := activate_iff.mp begin
    obtain ⟨q,ops,rfl⟩ := issue_iff.mp run
    rw [check_iff,check_iff,Runs.read_iff] at rest
    obtain ⟨checked,selected,done⟩ := rest
    cases done
    rw [ops]
    exact ⟨called,⟨checked,selected⟩,rfl,rfl⟩
  · rintro ⟨called,⟨checked,selected⟩,launch,rfl⟩
    obtain ⟨q,ops,sent⟩ := AsyncEdge.bind_some launch
    cases sent
    exact ⟨f,_,activate_iff.mpr ⟨called,issue_iff.mpr ⟨q,ops,rfl⟩⟩,check_iff.mpr
      ⟨checked,check_iff.mpr ⟨selected,.read .done⟩⟩⟩

end JsProof.Test262.AsyncRejectComposition
