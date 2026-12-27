import SuperCallClosed
import Test262SuperRead

/-! Link both argument profiles to SuperCall. All allocations share the
same proof. A failed argument leaves the parent's counter and the derived
this binding untouched. A successful parent observes the exact argument
list or the same object allocated while evaluating the literal. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SuperScripts
open SuperCall

inductive Failure where
  | argument (error : SpreadScripts.Failure)
  | unsupported
  | assertion

structure ItemStore where
  state : SpreadScripts.State := {}
  count : Nat := 0

section
open SpreadScripts

def itemCall (env : Setup) (slots : List Slot) (goal : Goal) : Closed ItemStore Failure (List Nat) where
  typeError := .argument .typeError
  arguments h :=
    match execute env h.state slots with
    | none => (.error .unsupported,h)
    | some t =>
      match t.failure with
      | none => (.ok t.items,{h with state := t})
      | some e => (.error (.argument e),{h with state := t})
  parent h args :=
    match goal with
    | .raises _ => (.ok (),h)
    | .returns body bump _ =>
      if body.all (Test.observe h.state args) then (.ok (),{h with count := h.count + bump})
      else (.error .assertion,h)

def itemResult (goal : Goal) (state : State) (n : Nat) :
    Receipt (Frame ItemStore) Failure Instance :=
  match goal with
  | .raises e => (.stopped .arguments (.argument e),start {state})
  | .returns _ _ expected => returned ⟨state,expected⟩ n

def ItemsPass (env : Setup) (slots : List Slot) (goal : Goal) : Prop :=
  ∃ final, SpreadScripts.Evaluates env {} slots final ∧
    final.items.length ≤ 4294967295 ∧ Observed .construct final goal ∧
    ∀ n, (itemCall env slots goal).Runs {} n (itemResult goal final n)

theorem items_iff (env : Setup) (slots : List Slot) (goal : Goal) :
    (SpreadScripts.Statement.mk env .construct slots goal).check = true ↔
      ItemsPass env slots goal := by
  rw [SpreadScripts.successful_iff]
  constructor
  · rintro ⟨final,steps,bound,observed⟩
    refine ⟨final,steps,bound,observed,?_⟩
    have ran := (SpreadScripts.execute_iff _ _ _ _).mpr steps
    intro n
    cases goal with
    | raises e =>
      have bad : final.failure = some e := observed.1
      apply Closed.arguments_error
      simp only [itemCall,ran,bad]
    | returns tests bump count =>
      obtain ⟨normal,_,passed,expected⟩ := observed
      have ok := (SpreadScripts.tests_iff _ _).mpr passed
      apply Closed.success (args := final.items) (t := {state := final})
      · simp only [itemCall,ran,normal]
      · simp only [itemCall,ok,ite_true,expected]
  · rintro ⟨final,steps,bound,observed,_⟩
    exact ⟨final,steps,bound,observed⟩

theorem ItemsPass.no_parent {env : Setup} {slots : List Slot}
    {err : SpreadScripts.Failure} (passed : ItemsPass env slots (.raises err)) (n : Nat) :
    ∃ final, SpreadScripts.Evaluates env {} slots final ∧ final.failure = some err ∧
      run ((itemCall env slots (.raises err)).ops n) .child (start {}) =
        (.stopped .arguments (.argument err),⟨⟨final,0⟩,0,none,false⟩) := by
  obtain ⟨final,steps,_,observed,super⟩ := passed
  exact ⟨final,steps,observed.1,SuperCall.Evaluates.run (super n)⟩

end

section
open CopyScripts

structure RecordStore where
  heap : Realm
  count : Nat := 0

def recordCall (es : List Entry) (body : List Test) (bump : Nat) :
    Closed RecordStore Failure Objects.ObjectId where
  typeError := .argument .typeError
  arguments h :=
    match literal h.heap es with
    | none => (.error .unsupported,h)
    | some (i,t) => (.ok i,{h with heap := t})
  parent h i :=
    match runTests (remember h.heap "obj" i) body with
    | none => (.error .assertion,h)
    | some t => (.ok (),⟨t,h.count+bump⟩)

def RecordPass (profile : CopyScripts.Profile) (env : List Setup) (es : List Entry)
    (body : List Test) (bump expected : Nat) : Prop :=
  helpers profile body = true ∧ 0+bump = expected ∧
    ∃ h i t after, Prepared initial env h ∧ Builds h es i t ∧
      Checked (remember t "obj" i) body after ∧
      ∀ n, (recordCall es body bump).Runs {heap := h} n (returned ⟨after,expected⟩ n)

theorem record_iff (profile : CopyScripts.Profile) (env : List Setup) (es : List Entry)
    (body : List Test) (bump expected : Nat) :
    (CopyScripts.Statement.mk env .construct es body bump expected).check profile = true ↔
      RecordPass profile env es body bump expected := by
  rw [CopyScripts.successful_iff]
  constructor
  · rintro ⟨used,_,⟨after,h,i,t,ready,built,checked⟩,count⟩
    refine ⟨used,count,h,i,t,after,ready,built,checked,?_⟩
    intro n
    have made := (literal_iff _ _ _ _).mpr built
    have done := (CopyScripts.tests_iff _ _ _).mpr checked
    apply Closed.success (args := i) (t := {heap := t})
    · simp only [recordCall,made]
    · simp only [recordCall,done,count]
  · rintro ⟨used,count,h,i,t,after,ready,built,checked,_⟩
    exact ⟨used,rfl,⟨after,h,i,t,ready,built,checked⟩,count⟩

end

end JsProof.Test262.SuperScripts
