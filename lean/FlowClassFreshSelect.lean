import FlowClassFreshPublic
import FlowClassFreshAtom

/-! Method lookup precedes any allocation by the explicit receiver or arguments. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FreshFlow
open Values Objects Fresh
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep)

variable {s t : World} {r : ObjectId} {q : Fresh.Call} {d : Fresh.Dispatch}

def receiver (source : ObjectId) : Option Fresh.Atom → Task ObjectId
  | none => .done source
  | some a => object a

theorem receiver_iff (id : ObjectId) (arg : Option Fresh.Atom) :
    Runs machine (receiver id arg) s r t ↔ rebound s id arg = some (r,t) := by
  cases arg with
  | none => exact Implements.done _
  | some a =>
    rw [receiver,object_iff,rebound]
    cases a.eval s with
    | none => constructor <;> intro h <;> cases h
    | some pair =>
      obtain ⟨v,w⟩ := pair
      cases v <;> constructor <;> intro h <;> cases h <;> rfl

def select (q : Fresh.Call) : Task Fresh.Dispatch :=
  (object q.base).bind fun id =>
  fetch (fun w => publicMethod w.heap id q.key) fun method =>
  fetch (fun w => lookup method w.functions) fun closure =>
  (receiver id q.rebind).bind fun target =>
  (arguments q.args).bind fun args =>
  .read fun after => .done ⟨closure,target,args,after⟩

theorem select_iff :
    Runs machine (select q) s d t ↔ Selected q s d ∧ d.state = t := by
  rw [select,Runs.bind_iff]
  constructor
  · rintro ⟨id,u,base,rest⟩
    obtain ⟨method,found,rest⟩ := fetch_iff.mp rest
    obtain ⟨fn,closed,rest⟩ := fetch_iff.mp rest
    obtain ⟨target,v,recv,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨args,w,passed,last⟩ := Runs.bind_iff.mp rest
    have done := Runs.read_iff.mp last
    cases done
    exact ⟨⟨id,u,method,v,object_iff.mp base,found,closed,
      (receiver_iff _ _).mp recv,(arguments_iff _).mp passed⟩,rfl⟩
  · rintro ⟨⟨id,u,method,v,base,found,closed,recv,passed⟩,rfl⟩
    exact ⟨id,u,object_iff.mpr base,fetch_iff.mpr ⟨method,found,fetch_iff.mpr
      ⟨d.closure,closed,Runs.bind_iff.mpr ⟨d.receiver,v,(receiver_iff _ _).mpr recv,
        Runs.bind_iff.mpr ⟨d.args,d.state,(arguments_iff _).mpr passed,.read .done⟩⟩⟩⟩⟩

theorem selected_iff : Selected q s d ↔ q.select s = some d := by
  refine ⟨?_,selected⟩
  rintro ⟨id,ready,method,next,base,found,closed,recv,passed⟩
  rw [Call.select,base]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [found]
  dsimp only [Option.bind_some]
  rw [closed]
  dsimp only [Option.bind_some]
  rw [recv]
  dsimp only [Option.bind_some]
  rw [passed]; rfl

end JsProof.Test262.Classes.FreshFlow
