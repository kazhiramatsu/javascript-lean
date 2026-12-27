import Test262TypedArrayOrdinaryLoop

/-! The helper can visit a callback with a second parameter which the
body ignores. Every selected invocation is nevertheless covered. The
same key loop runs after allocation for each selected constructor. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayOrdinary
open Objects TypedArrays
open Values (Text)
open TypedArrayFamily (Features Factory Visits)
open TypedArrayIndex (Sample Prepared)

structure Program where
  setup : List Action
  keys : Option (List Text)
  sample : Sample
  sweep : Bool
  actions : List Action
  deriving Repr, Lean.ToExpr

def Program.detach (p : Program) := p.sample.detached

def Program.options (p : Program) (flags : Features) :=
  if p.sweep then TypedArraySetup.factories .mutable flags else p.sample.options flags

def Program.effective (p : Program) (f : Factory) : Factory :=
  if p.sweep then .passthrough else f

theorem selected {p : Program} (uses : f ∈ p.options flags) : p.effective f ∈ p.sample.options flags := by
  rw [Program.options] at uses
  rw [Program.effective]
  cases mode : p.sweep with
  | false => rw [mode] at uses;exact uses
  | true =>
    change Factory.passthrough ∈ p.sample.options flags
    rw [Sample.options]
    cases p.sample.via with
    | false => rw [flags.only_passthrough];exact .head _
    | true =>
      obtain ⟨a,b,c⟩ := flags
      cases a <;> cases b <;> cases c <;> exact .head _

def Iteration (p : Program) (h : Store) (little : Bool) (f : Factory) (kind : Element) :=
  ∃ mem, Prepared p.sample kind (p.effective f) little mem ∧
    Execution h p.actions p.detach p.keys

structure Invoked (p : Program) (h : Store) : Prop where
  executed : Execution h p.actions p.detach p.keys
  runs : ∀ (flags : Features) (half little : Bool) (f : Factory), f ∈ p.options flags →
    Visits (Iteration p h little f) (p.sample.family.elements half)

structure Verified (p : Program) : Prop where
  contents : p.sample.check = true
  startup : ∀ a ∈ p.setup, legal [] a
  invokes : ∃ h, Steps [] start p.setup h ∧ Invoked p h

def check (p : Program) :=
  p.sample.check && p.setup.all (permits []) &&
    match run [] start p.setup with
    | none => false
    | some h => batch h p.actions p.detach p.keys

theorem verified_iff : check p = true ↔ Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,admitted_iff]
  constructor
  · rintro ⟨⟨valid,init⟩,ok⟩
    cases done : run [] start p.setup with
    | none => rw [done] at ok;cases ok
    | some h =>
      rw [done] at ok
      have executed := execution_iff.mp ok
      refine ⟨valid,init,h,steps_iff.mp done,executed,?_⟩
      intro flags half little factory chosen
      apply TypedArrayFamily.visits_iff.mpr
      intro k hit
      obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared valid hit (selected chosen) little
      exact ⟨mem,ready,executed⟩
  · rintro ⟨valid,init,h,done,trace⟩
    rw [steps_iff.mpr done]
    exact ⟨⟨valid,init⟩,execution_iff.mpr trace.executed⟩

end JsProof.Test262.TypedArrayOrdinary
