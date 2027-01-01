import FlowClassReturnFinally
import FlowClassReturnClose

/-! Body concatenation corresponds to a cut in the machine. Only a normal
    completion runs the second range; a return or throw skips it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ReturnFlow
open Values Objects Derived
open Flow (Runs)
open Flow.Effect (Implements)

def step (d : Definition) : Derived.Step → Status
  | .perform op => execute d op
  | .attempt a => attempt d a
  | .forOf _ src value => forOf d src value

theorem step_iff (d op) :
    Implements machine (step d op) (fun s => executeStep d s op) := by
  cases op with
  | perform => exact execute_iff _ _
  | attempt => exact attempt_iff _ _
  | forOf => exact forOf_iff _ _ _

def body (d : Definition) := many (step d)

theorem body_iff (d xs) :
    Implements machine (body d xs) (fun s => runBody d s xs) := by
  induction xs with
  | nil => exact Implements.done _
  | cons x xs ih => exact continue_iff (step_iff d x) ih

variable {s t : State} {out : Derived.Exit}

theorem reaches_iff {d xs} :
    Runs machine (body d xs) s out t ↔ Reaches d s xs (out,t) := by
  rw [body_iff]
  constructor
  · exact reaches
  · suffices ∀ {s xs r}, Reaches d s xs r → runBody d s xs = some r from this
    intro s xs r run
    induction run with
    | done => rfl
    | next eq _ ih => rw [runBody,eq]; exact ih
    | returned eq | raised eq => rw [runBody,eq]; rfl

theorem many_append {α : Type} {f : α → Status} {xs ys : List α} :
    Runs machine (many f (xs ++ ys)) s out t ↔
      ∃ first u, Runs machine (many f xs) s first u ∧
        Runs machine (resume (many f ys) first) u out t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · exact fun ran => ⟨.normal,s,.done,ran⟩
    · rintro ⟨_,_,empty,ran⟩
      cases empty
      exact ran
  | cons x xs ih =>
    rw [List.cons_append,many,Runs.bind_iff]
    constructor
    · rintro ⟨first,u,left,right⟩
      cases first with
      | normal =>
        obtain ⟨mid,v,rest,last⟩ := ih.mp right
        exact ⟨mid,v,Runs.bind_iff.mpr ⟨_,_,left,rest⟩,last⟩
      | _ =>
        cases right
        exact ⟨_,_,Runs.bind_iff.mpr ⟨_,_,left,.done⟩,.done⟩
    · rintro ⟨mid,v,head,last⟩
      obtain ⟨status,u,one,more⟩ := Runs.bind_iff.mp head
      refine ⟨status,u,one,?_⟩
      cases status with
      | normal => exact ih.mpr ⟨mid,v,more,last⟩
      | _ => cases more; exact last

def Evaluates {α : Type} (p : Task α) (s : State) (a : α) (t : State) : Prop :=
  Flow.VM.Trace base (Flow.VM.start p s) (Flow.VM.start (.done a) t)

theorem append_iff {d xs ys} :
    Evaluates (body d (xs ++ ys)) s out t ↔
      ∃ first u, Evaluates (body d xs) s first u ∧
        Evaluates (resume (body d ys) first) u out t := by
  rw [Evaluates,Flow.VM.execution_iff,body,many_append]
  constructor
  · rintro ⟨_,_,head,last⟩
    exact ⟨_,_,Flow.VM.execution_iff.mpr head,Flow.VM.execution_iff.mpr last⟩
  · rintro ⟨_,_,head,last⟩
    exact ⟨_,_,Flow.VM.execution_iff.mp head,Flow.VM.execution_iff.mp last⟩

end JsProof.Test262.Classes.ReturnFlow
