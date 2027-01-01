import FlowClassStampWorld

/-! The selected method may have come from a proxy target. Its receiver
    is the original reference, including on the forwarding path. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.StampFlow
open Values Objects Stamp
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep Operation)

variable {w t : World} {r id : ObjectId} {method : String}
  {status : Objects.Completion Datum} {q : Stamp.Call}

def select (r : ObjectId) (method : String) : Task ObjectId :=
  fetch (fun _ => nameKey method) fun key =>
  .read fun w =>
    (proxy (get w.routes r key)).bind fun
      | .normal (.object fid) => .done fid
      | _ => .blocked "expected a method reference"

theorem select_iff :
    Runs machine (select r method) w id t ↔ Selected w r method id t := by
  rw [select,fetch_iff]
  constructor
  · rintro ⟨key,named,more⟩
    obtain ⟨out,_,ran,last⟩ := proxy_bind.mp (Runs.read_iff.mp more)
    cases out with
    | normal v =>
      cases v <;> cases last
      exact ⟨_,_,named,(get_iff _ _ _).mp ran,rfl⟩
    | _ => cases last
  · rintro ⟨key,view,named,run,rfl⟩
    exact ⟨key,named,.read (proxy_bind.mpr ⟨_,_,(get_iff _ _ _).mpr run,.done⟩)⟩

theorem selected_iff : Selected w r method id t ↔ Stamp.select w r method = some (id,t) := by
  refine ⟨?_,selected⟩
  rintro ⟨key,view,named,read,rfl⟩
  rw [Stamp.select,named]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [read]; rfl

def executeMethod (r : ObjectId) (method : String) : Task (Objects.Completion Datum) :=
  (select r method).bind fun fid => body (ClassFlow.send 2 fid r .undef)

theorem receiver :
    Runs machine (executeMethod r method) w status t ↔ ∃ fid after h,
      Selected w r method fid after ∧
      Runs ClassFlow.machine (ClassFlow.send 2 fid r .undef) after.heap status h ∧
      t = {after with heap := h} := by
  rw [executeMethod,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,start,last⟩
    obtain ⟨_,ran,rfl⟩ := body_iff.mp last
    exact ⟨_,_,_,select_iff.mp start,ran,rfl⟩
  · rintro ⟨_,_,_,lookup,run,rfl⟩
    exact ⟨_,_,select_iff.mpr lookup,body_iff.mpr ⟨_,run,rfl⟩⟩

theorem executeMethod_iff (r : ObjectId) (method : String) :
    Implements machine (executeMethod r method) (fun w => Stamp.executeMethod w r method) := by
  intro w out t
  rw [receiver]
  constructor
  · rintro ⟨fid,after,h,chosen,ran,rfl⟩
    have ok : applyCode 2 fid r .undef after.heap = some (out,h) :=
      (ClassFlow.calls 2 _ _ _).mp ran
    dsimp only [Stamp.executeMethod]
    rw [selected_iff.mp chosen]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ok]; rfl
  · intro ok
    obtain ⟨_,_,_,chosen,called,eq⟩ := receiver_unchanged ok
    exact ⟨_,_,_,chosen,(ClassFlow.calls 2 _ _ _).mpr called,eq⟩

def invoke (q : Stamp.Call) : Task (Objects.Completion Datum) :=
  fetch (fun w => bound w.heap q.target) fun id => executeMethod id q.method

theorem invoke_iff (q : Stamp.Call) :
    Implements machine (invoke q) q.invoke := by
  intro w out t
  rw [invoke,fetch_iff,Stamp.Call.invoke]
  constructor
  · rintro ⟨id,found,ran⟩
    rw [found]
    exact (executeMethod_iff _ _).mp ran
  · intro ok
    obtain ⟨id,found,ran⟩ := splitBind ok
    exact ⟨id,found,(executeMethod_iff _ _).mpr ran⟩

end JsProof.Test262.Classes.StampFlow
