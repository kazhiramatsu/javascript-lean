import FlowAssignExprTerm

/-!
A declaration is prepared once, before the command list starts. An outer
assignment verifies its target before evaluating the inner expression.
Equality checks use the resulting heap including all expression effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.CompoundComposition
open Values Objects
open JsProof.Test262.Compound
open ObjectBox (World State)
open GeneratorMeta (V flag num)
open Objects.Compound (Operator Binary Actions Arithmetic)
open Flow.Effect (Implements)
open Flow.ObjectEffect (normal inspect require)
open Flow (Runs)

variable {sys : Runtime} {h t : World} {c : Command}

def declare (c : Command) : Code Unit :=
  Flow.ObjectEffect.prepare fun h => Compound.prepare h c

theorem declaration_iff : Runs sys (declare c) h () t ↔ Compound.prepare h c = some t :=
  Flow.ObjectEffect.prepare_iff

def command : Command → Code Unit
  | .declare _ => .done ()
  | .assign _ x e =>
    (inspect fun h => (ObjectBox.lookup h x).isSome).bind fun _ =>
      (expr e).bind fun v => .read fun t => .write (ObjectBox.put t x v) (.done ())
  | .evaluate e => (expr e).bind fun _ => .done ()
  | .sameBinding e x => (expr e).bind fun v =>
      inspect fun t => decide (ObjectBox.lookup t x = some v)
  | .check comp e expected => (expr e).bind fun v => require (comp.test v expected)

theorem command_iff : Runs sys (command c) h () t ↔ Step h c t := by
  cases c with
  | declare x =>
    rw [command]
    exact ⟨fun p => by cases p; exact .declare,fun p => by cases p; exact .done⟩
  | assign decl x e =>
    rw [command,Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,_,seen,rest⟩
      obtain ⟨valid,rfl⟩ := Flow.ObjectEffect.inspect_iff.mp seen
      obtain ⟨_,_,ev,put⟩ := Runs.bind_iff.mp rest
      cases Runs.write_iff.mp (Runs.read_iff.mp put)
      exact .assign valid (expr_iff.mp ev)
    · intro ok
      cases ok with
      | assign valid ev =>
        exact ⟨(),_,Flow.ObjectEffect.inspect_iff.mpr ⟨valid,rfl⟩,
          Runs.bind_iff.mpr ⟨_,_,expr_iff.mpr ev,.read (.write .done)⟩⟩
  | evaluate e =>
    rw [command,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,ev,done⟩; cases done; exact .evaluate (expr_iff.mp ev)
    · intro ok
      cases ok with
      | evaluate ev => exact ⟨_,_,expr_iff.mpr ev,.done⟩
  | sameBinding e x =>
    rw [command,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,ev,seen⟩
      obtain ⟨hit,rfl⟩ := Flow.ObjectEffect.inspect_iff.mp seen
      exact .sameBinding (expr_iff.mp ev) (of_decide_eq_true hit)
    · intro ok
      cases ok with
      | sameBinding ev hit =>
        exact ⟨_,_,expr_iff.mpr ev,Flow.ObjectEffect.inspect_iff.mpr ⟨decide_eq_true hit,rfl⟩⟩
  | check comp e expected =>
    rw [command,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,ev,seen⟩
      obtain ⟨hit,rfl⟩ := Flow.ObjectEffect.require_iff.mp seen
      exact .check (expr_iff.mp ev) hit
    · intro ok
      cases ok with
      | check ev hit =>
        exact ⟨_,_,expr_iff.mpr ev,Flow.ObjectEffect.require_iff.mpr ⟨hit,rfl⟩⟩

theorem step_iff : Runs sys (command c) h () t ↔ step h c = some t :=
  command_iff.trans Compound.step_iff.symm

end JsProof.Test262.CompoundComposition
