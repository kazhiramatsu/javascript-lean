import JSourceCallPositionTrace

/-!
A second request is generated only when the state at the first test
was truthy. Its frame carries false after that command's own update.
An initially false input therefore does not identify a second request.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallPosition
open Typed CallTree CallReader
open Pipe (Package)

variable {source : String} {q child other : Code} {p : Package} {args : List Code}
  {i j a b : Nat} {k l : Token} {path alt : List Nat}

open CallVisit (Event Rule events localState)
variable {s : Flow.World} {x : Flow.Val} {cmds : List Param.Command} {n : Nat}
  {e : Event} {d : Detail} {accepts : Rule} {jump after : Bool}

def AtTest (s : Flow.World) (i : Nat) (x : Flow.Val) (cmds : List Param.Command)
    (d : Detail) : Prop :=
  ∃ pre jump post after, cmds = pre ++ .reset jump :: post ∧
    d.focus = .test (i + pre.length) after ∧ d.probe.request = Param.request jump false ∧
      if after then
        Flow.truth (Param.compute pre x) = true ∧ d.probe.state = Param.state s (Flow.flag false)
      else d.probe.state = Param.state s (Param.compute pre x)

theorem AtTest.later {c : Param.Command} (h : AtTest s (i+1) (Param.value c x) cmds d) :
    AtTest s i x (c :: cmds) d := by
  obtain ⟨pre,jump,post,after,eq,seen,req,state⟩ := h
  refine ⟨c :: pre,jump,post,after,by rw [eq,List.cons_append],?_,req,?_⟩
  · rw [seen,List.length_cons,show i + 1 + pre.length = i + (pre.length + 1) by omega]
  · rw [Param.compute]
    exact state

theorem notes_explain (h : d ∈ notes e s i x cmds) :
    d.probe.owner = e ∧ AtTest s i x cmds d := by
  induction cmds generalizing i x with
  | nil => cases h
  | cons c cmds ih =>
    cases c with
    | write bit =>
      obtain ⟨eq,prop⟩ := ih (i := i+1) (x := Flow.flag bit) h
      exact ⟨eq,prop.later⟩
    | reset jump =>
      rw [notes,List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨rfl,[],jump,cmds,false,rfl,rfl,rfl,rfl⟩
      have tail (hit : d ∈ notes e s (i+1) (Param.after x) cmds) :
          d.probe.owner = e ∧ AtTest s i x (.reset jump :: cmds) d := by
        obtain ⟨eq,prop⟩ := ih hit
        exact ⟨eq,prop.later⟩
      split at h
      · rename_i on
        rcases List.mem_cons.mp h with rfl|other
        · exact ⟨rfl,[],jump,cmds,true,rfl,rfl,rfl,on,rfl⟩
        · exact tail other
      · exact tail h

def Explains (s : Flow.World) (d : Detail) : Prop :=
  (d.focus = .invoke ∧ d.probe.request = d.probe.owner.request ∧ d.probe.state = s) ∨
    AtTest (localState s .undef) 0 (GuardInput.actual d.probe.owner.record.inputs)
      d.probe.owner.record.source.cmds d

theorem trace_explains (h : d ∈ traces q n x s) :
    d.probe.owner ∈ events n 0 x q ∧ Explains s d := by
  obtain ⟨e,index,item⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp item with rfl|present
  · exact ⟨index,.inl ⟨rfl,rfl,rfl⟩⟩
  · obtain ⟨rfl,proof⟩ := notes_explain present
    exact ⟨index,.inr proof⟩

theorem Explains.invoke_iff (h : Explains s d) :
    d.focus = .invoke ↔ d.probe.request = d.probe.owner.request := by
  rcases h with ⟨atCall,op,_⟩ | ⟨_,_,_,_,_,atLoop,op,_⟩
  · exact iff_of_true atCall op
  · rw [atLoop,op]
    exact iff_of_false (fun eq => by cases eq) (fun eq => by cases eq)

theorem Explains.command (h : Explains s d) (mark : d.focus = .test i after) :
    ∃ jump, d.probe.owner.record.source.cmds[i]? = some (.reset jump) ∧
      d.probe.request = Param.request jump false := by
  rcases h with ⟨atCall,_⟩ | ⟨pre,jump,post,flag,eq,atLoop,op,_⟩
  · cases atCall.symm.trans mark
  · cases atLoop.symm.trans mark
    refine ⟨jump,?_,op⟩
    rw [eq,Nat.zero_add,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl

theorem Explains.updated (h : Explains s d) (mark : d.focus = .test i true) :
    ∃ pre jump post, d.probe.owner.record.source.cmds = pre ++ .reset jump :: post ∧
      pre.length = i ∧ Flow.truth (Param.compute pre (GuardInput.actual d.probe.owner.record.inputs)) = true ∧
      d.probe.state = Param.state (localState s .undef) (Flow.flag false) := by
  rcases h with ⟨atCall,_⟩ | ⟨pre,jump,post,flag,eq,atLoop,_,effect⟩
  · cases atCall.symm.trans mark
  · cases atLoop.symm.trans mark
    exact ⟨pre,jump,post,eq,(Nat.zero_add _).symm,effect⟩

theorem first_explains (failed : first accepts n q x s = some d) :
    d.probe.owner ∈ events n 0 x q ∧ Explains s d :=
  trace_explains (List.mem_of_find?_eq_some failed)

end JsProof.JSCert.Source.CallPosition

#print axioms JsProof.JSCert.Source.CallPosition.AtTest.later
#print axioms JsProof.JSCert.Source.CallPosition.notes_explain
#print axioms JsProof.JSCert.Source.CallPosition.trace_explains
#print axioms JsProof.JSCert.Source.CallPosition.Explains.invoke_iff
#print axioms JsProof.JSCert.Source.CallPosition.Explains.command
#print axioms JsProof.JSCert.Source.CallPosition.Explains.updated
#print axioms JsProof.JSCert.Source.CallPosition.first_explains
