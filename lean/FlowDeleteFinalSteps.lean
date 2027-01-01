import FlowVariableTarget
import FlowDeleteOrdinary
import Test262DeleteFinal

/-!
A strict write to a deleted field on a nonextensible receiver throws.
A deletion on RegExp itself occurs after the instance has been stored.
Use the same compiled assignment in all three positions, including the
one whose RHS is a nested request to the deletion operator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.DeleteComposition.Final
open Objects DeleteFinal
open Flow.Effect (Implements)
open Flow.ObjectEffect (normal normal_iff lift atomic)
open GeneratorMeta (V str num flag unpack repack)
open ObjectBox (World)
open AssignmentVariable (scope)
open VariableComposition (target target_exact)
open Ordinary (Code expand)

abbrev sys := Flow.plain expand

def erase (strict : Bool) (x k : String) : Code (Objects.Completion Bool) :=
  .send (strict,scope,.member x (str k))

theorem erase_exact (strict : Bool) (x k : String) :
    Implements sys (erase strict x k)
      (DeleteOrdinary.Ref.run strict scope (.member x (str k))) :=
  Ordinary.deleted_iff.trans Deletion.run_iff.symm

def removeLength (strict : Bool) : Code (Objects.Completion V) :=
  (erase strict "RegExp" "length").bind fun result =>
    .read fun t =>
      let done := Outcome.map flag (result,t)
      .write done.2 (.done done.1)

theorem removeLength_exact (strict : Bool) :
    Implements sys (removeLength strict) (Length.removeLength strict) :=
  Flow.ObjectEffect.map (erase_exact _ _ _) (Outcome.map flag)

def assignment (strict : Bool) (n : Nat) : Code (Objects.Completion V) :=
  target strict (.member "a" (str "x")) (.done (.normal (num n)))

theorem assignment_exact (strict : Bool) (n : Nat) :
    Implements sys (assignment strict n) (Prevent.assign strict n) :=
  target_exact _ (Implements.done _)

def rejected (code : Code (Objects.Completion V)) : Code Unit :=
  code.bind fun
    | .typeError => .done ()
    | _ => .blocked "expected TypeError"

variable {h t : World} {strict : Bool} {x y n : Nat}

theorem rejected_iff {code : Code (Objects.Completion V)} :
    Flow.Runs sys (rejected code) h () t ↔ Flow.Runs sys code h .typeError t := by
  rw [rejected,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨result,_,step,done⟩
    cases result <;> cases done
    exact step
  · intro step; exact ⟨_,_,step,.done⟩

def confirmed (code : Code (Objects.Completion Bool)) (rest : Code Unit) : Code Unit :=
  normal code fun b => if b then rest else .blocked "expected success"

theorem confirmed_iff {code : Code (Objects.Completion Bool)} {rest : Code Unit} :
    Flow.Runs sys (confirmed code rest) h () t ↔
      ∃ u, Flow.Runs sys code h (.normal true) u ∧ Flow.Runs sys rest u () t := by
  rw [confirmed,normal_iff]
  constructor
  · rintro ⟨b,u,step,tail⟩
    cases b with
    | false => cases tail
    | true => exact ⟨_,step,tail⟩
  · rintro ⟨_,step,tail⟩; exact ⟨true,_,step,tail⟩

def prevent (strict : Bool) (n : Nat) : Code Unit :=
  confirmed (erase strict "a" "x")
    (confirmed (lift (Prevent.prevent strict)) (rejected (assignment strict n)))

def first (strict : Bool) : Code (Objects.Completion V) :=
  target strict (.binding "a") (lift (Length.construct strict))

def last (strict : Bool) : Code (Objects.Completion V) :=
  target strict (.binding "b") (removeLength strict)

def length (strict : Bool) : Code Unit :=
  normal (first strict) fun _ => normal (last strict) fun _ => .done ()

theorem first_exact (strict : Bool) : Implements sys (first strict) (Length.first strict) :=
  target_exact _ (atomic _)

theorem last_exact (strict : Bool) : Implements sys (last strict) (Length.last strict) :=
  target_exact _ (removeLength_exact _)

def Evaluates (init : Option World) (code : Code Unit) (t : World) : Prop :=
  ∃ s, init = some s ∧
    Flow.VM.Trace expand (Flow.VM.start code s) (Flow.VM.start (.done ()) t)

theorem prevent_iff :
    Evaluates (Prevent.init strict x y) (prevent strict n) t ↔
      Prevent.run strict x y n = some t := by
  rw [Prevent.run]
  constructor
  · rintro ⟨s,setup,ran⟩
    rw [Flow.VM.execution_iff,prevent,confirmed_iff] at ran
    obtain ⟨u,deleted,tail⟩ := ran
    obtain ⟨v,locked,failed⟩ := confirmed_iff.mp tail
    have deleted' : Prevent.delete strict s = some (.normal true,u) :=
      (erase_exact _ _ _).mp deleted
    have stored := (assignment_exact _ _).mp (rejected_iff.mp failed)
    exact repack setup (repack deleted' (repack (Flow.Runs.action_iff.mp locked)
      (repack stored rfl)))
  · intro ok
    obtain ⟨s,setup,rest⟩ := unpack ok
    obtain ⟨⟨result,u⟩,deleted,rest⟩ := unpack rest
    cases result <;> try cases rest
    rename_i b
    cases b <;> try cases rest
    obtain ⟨⟨result,v⟩,locked,rest⟩ := unpack rest
    cases result <;> try cases rest
    rename_i b
    cases b <;> try cases rest
    obtain ⟨⟨result,w⟩,failed,done⟩ := unpack rest
    cases result <;> cases done
    exact ⟨_,setup,Flow.VM.execution_iff.mpr (confirmed_iff.mpr
      ⟨_,(erase_exact _ _ _).mpr deleted,confirmed_iff.mpr
        ⟨_,Flow.Runs.action_iff.mpr locked,rejected_iff.mpr ((assignment_exact _ _).mpr failed)⟩⟩)⟩

theorem length_iff :
    Evaluates Length.prepare (length strict) t ↔ Length.run strict = some t := by
  rw [Length.run]
  constructor
  · rintro ⟨s,setup,ran⟩
    rw [Flow.VM.execution_iff,length,normal_iff] at ran
    obtain ⟨_,_,created,tail⟩ := ran
    obtain ⟨_,_,deleted,done⟩ := normal_iff.mp tail
    cases done
    exact repack setup (repack ((first_exact _).mp created)
      (repack ((last_exact _).mp deleted) rfl))
  · intro ok
    obtain ⟨s,setup,rest⟩ := unpack ok
    obtain ⟨⟨result,u⟩,created,rest⟩ := unpack rest
    cases result <;> try cases rest
    obtain ⟨⟨result,v⟩,deleted,done⟩ := unpack rest
    cases result <;> cases done
    exact ⟨_,setup,Flow.VM.execution_iff.mpr (normal_iff.mpr
      ⟨_,_,(first_exact _).mpr created,normal_iff.mpr ⟨_,_,(last_exact _).mpr deleted,.done⟩⟩)⟩

end JsProof.Test262.DeleteComposition.Final
