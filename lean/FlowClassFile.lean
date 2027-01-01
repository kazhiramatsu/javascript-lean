import FlowClassPropertyFile

/-!
The plain class profile embeds into the property profile without adding
heap operations. This gives a second composition rule. Plain statements
can follow helper statements on the surviving heap, or run before them.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ClassFlow
open Values Objects
open Flow (Plan Runs)

def embed (xs : List Statement) : List WithProperties.Step :=
  xs.map WithProperties.Step.standard

variable {h t : Store} {xs ys : List Statement} {fuel : Nat}

theorem embedded {f : Apply} :
    WithProperties.Completes f h (embed xs) t ↔ Classes.Completes f h xs t := by
  induction xs generalizing h with
  | nil =>
    constructor
    · intro c; cases c; exact .done
    · intro c; cases c; exact .done
  | cons s ss ih =>
    constructor
    · intro c
      cases c with
      | step head tail =>
        cases head with
        | standard obs pass => exact .step obs pass (ih.mp tail)
    · intro c
      cases c with
      | step obs pass tail => exact .step (.standard obs pass) (ih.mpr tail)

def Evaluates (fuel : Nat) (h : Store) (xs : List Statement) (t : Store) : Prop :=
  PropertyFlow.Evaluates fuel h (embed xs) t

theorem evaluates_iff :
    Evaluates fuel h xs t ↔ Classes.Completes (applyCode fuel) h xs t :=
  PropertyFlow.evaluates_iff.trans embedded

theorem append_iff : Evaluates fuel h (xs ++ ys) t ↔
    ∃ mid, Evaluates fuel h xs mid ∧ Evaluates fuel mid ys t := by
  rw [Evaluates,embed,List.map_append]
  exact PropertyFlow.append_iff

theorem after_helper {prior : List WithProperties.Step} :
    PropertyFlow.Evaluates fuel h (prior ++ embed xs) t ↔
      ∃ mid, WithProperties.Completes (applyCode fuel) h prior mid ∧
        Classes.Completes (applyCode fuel) mid xs t := by
  rw [PropertyFlow.append_iff]
  exact ⟨fun ⟨_,a,b⟩ => ⟨_,PropertyFlow.evaluates_iff.mp a,evaluates_iff.mp b⟩,
    fun ⟨_,a,b⟩ => ⟨_,PropertyFlow.evaluates_iff.mpr a,evaluates_iff.mpr b⟩⟩

def scriptOf (p : Classes.Program) : WithProperties.Script := ⟨p.classes,embed p.statements⟩

def Execution (fuel : Nat) (p : Classes.Program) (t : Store) : Prop :=
  PropertyFlow.Execution fuel (scriptOf p) t

theorem execution_iff {p : Classes.Program} :
    Execution fuel p t ↔ p.run fuel = some t := by
  rw [Execution,PropertyFlow.execution_iff,Classes.Program.run]
  constructor
  · rintro ⟨mid,init,all⟩
    change declarations (applyCode fuel) empty p.classes = _ at init
    rw [init]
    exact (Classes.steps_iff ..).mpr (embedded.mp all)
  · cases init : declarations (applyCode fuel) empty p.classes with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨out,mid⟩ := pair
      cases out with
      | typeError | throwValue => intro bad; cases bad
      | normal =>
        exact fun ok => ⟨mid,init,embedded.mpr ((Classes.steps_iff ..).mp ok)⟩

def Success (p : Classes.Program) (fuel : Nat) : Prop := ∃ t, Execution fuel p t

theorem script_success_iff {p : Classes.Program} : Success p fuel ↔ p.success fuel := by
  rw [← Classes.Program.run_iff]
  constructor
  · rintro ⟨t,exec⟩
    rw [execution_iff.mp exec]; rfl
  · intro ran
    cases result : p.run fuel with
    | none => rw [result] at ran; cases ran
    | some t => exact ⟨t,execution_iff.mpr result⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ Classes.parse ts = some p ∧
    p.statements ≠ [] ∧ ∃ n, Success p n

theorem pass_iff {strict effective} :
    Pass strict effective ↔ Classes.Pass strict effective := by
  constructor
  · rintro ⟨_,_,lex,parsed,live,_,ok⟩
    exact ⟨_,_,lex,parsed,live,_,script_success_iff.mp ok⟩
  · rintro ⟨_,_,lex,parsed,live,_,ok⟩
    exact ⟨_,_,lex,parsed,live,_,script_success_iff.mpr ok⟩

end JsProof.Test262.Classes.ClassFlow
