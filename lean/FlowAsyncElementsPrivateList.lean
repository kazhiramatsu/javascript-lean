import FlowAsyncElementsPrivateCheck

/-! A successful list of private calls preserves the method and
    getter table, including through callback execution. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open Classes.PrivateGenerator (Table World)
variable {h t u : Store}

variable {w after : World} {events : List Fields.Event} {cmds : List PrivateGenerator.Check}

theorem private_collect_iff :
    PrivateGenerator.Completes w cmds events after ↔ after.table = w.table ∧
      Runs machine (collect (privateCheck false w.table) cmds) w.heap events after.heap := by
  induction cmds generalizing w events with
  | nil =>
    constructor
    · intro ok; cases ok; exact ⟨rfl,.done⟩
    · obtain ⟨table,h⟩ := w
      obtain ⟨table',t⟩ := after
      rintro ⟨same,ok⟩
      rw [collect,Runs.done_iff] at ok
      dsimp only at same ok
      obtain ⟨rfl,rfl⟩ := ok
      cases same
      exact .done
  | cons c cs ih =>
    rw [collect_cons]
    constructor
    · intro ok
      cases ok with
      | next first rest =>
        obtain ⟨same,run⟩ := private_check_iff.mp first
        obtain ⟨endTable,tail⟩ := ih.mp rest
        rw [same] at tail
        exact ⟨endTable.trans same,_,_,_,run,tail,rfl⟩
    · rintro ⟨same,evt,mid,tail,first,rest,rfl⟩
      exact .next (after:=⟨w.table,mid⟩) (private_check_iff.mpr ⟨rfl,first⟩)
        (ih.mpr ⟨same,rest⟩)

theorem private_collect_exact :
    PrivateGenerator.execute w cmds = some (events,after) ↔ after.table = w.table ∧
      Runs machine (collect (privateCheck true w.table) cmds) w.heap events after.heap := by
  induction cmds generalizing w events with
  | nil =>
    obtain ⟨table,h⟩ := w
    obtain ⟨table',t⟩ := after
    rw [PrivateGenerator.execute,collect,Runs.done_iff]
    constructor
    · intro ok; cases ok; exact ⟨rfl,rfl,rfl⟩
    · dsimp only
      rintro ⟨rfl,rfl,rfl⟩
      rfl
  | cons c cs ih =>
    rw [PrivateGenerator.execute,collect_cons]
    constructor
    · intro ok
      obtain ⟨⟨evt,mid⟩,one,more⟩ := Fields.splitBind ok
      obtain ⟨⟨tail,last⟩,rest,done⟩ := Fields.splitBind more
      cases done
      obtain ⟨same,run⟩ := private_check_exact.mp one
      obtain ⟨endTable,steps⟩ := ih.mp rest
      rw [same] at steps
      exact ⟨endTable.trans same,_,_,_,run,steps,rfl⟩
    · rintro ⟨same,evt,mid,tail,first,rest,rfl⟩
      apply following ((private_check_exact (w:=w) (cmd:=c) (evt:=evt)
        (after:=⟨w.table,mid⟩)).mpr ⟨rfl,first⟩)
      exact following ((ih (w:=⟨w.table,mid⟩) (events:=tail)).mpr ⟨same,rest⟩) rfl

theorem private_callback (table : Table) (cs : List PrivateGenerator.Check) :
    Updates ((collect (privateCheck true table) cs).bind fun _ => .done ()) h
      (AsyncElements.checkPrivate table cs h) := by
  intro t
  rw [Runs.bind_iff,AsyncElements.checkPrivate]
  constructor
  · rintro ⟨events,next,run,last⟩
    cases last
    exact following ((private_collect_exact (w:=⟨table,h⟩) (cmds:=cs) (events:=events)
      (after:=⟨table,t⟩)).mpr ⟨rfl,run⟩) rfl
  · intro ok
    obtain ⟨⟨events,after⟩,exec,last⟩ := Fields.splitBind ok
    cases last
    exact ⟨events,after.heap,(private_collect_exact.mp exec).2,.done⟩

end JsProof.Test262.AsyncElementsComposition
