import Test262ClassGrammarParse
import Test262ClassGrammarObserve

/-!
Complete Script proof. A Script without harness calls must still evaluate
a nonempty sequence of validated classes. Each step produces a binding, a
fresh constructor and prototype with the specified mutual own properties.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Grammar
open Values Objects

def Program.run (p : Program) : Option (List Observation × Store) := do
  let h ← loadClasses empty p.classes
  if p.classes.all (fun d => d.bound h) then runChecks h p.assertions else none

def Program.check (p : Program) (helper : Bool) : Bool :=
  p.valid helper && p.run.isSome

def Program.Success (p : Program) (helper : Bool) : Prop :=
  p.valid helper = true ∧ p.classes ≠ [] ∧
  ∃ h trace after, Loaded empty p.classes h ∧
    (∀ d, d ∈ p.classes → d.Bound h) ∧ Checked h p.assertions trace after

theorem all_bound {ds : List Declaration} {h : Store}
    (ready : ds.all (fun d => d.bound h) = true) :
    ∀ d, d ∈ ds → d.Bound h := by
  induction ds with
  | nil => intro d mem; cases mem
  | cons first rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ready
    intro d mem
    cases mem with
    | head => exact Declaration.binding ready.1
    | tail _ inRest => exact ih ready.2 d inRest

theorem Program.success {p : Program} {helper} (ok : p.check helper = true) :
    p.Success helper := by
  rw [check,Bool.and_eq_true] at ok
  refine ⟨ok.1,?_,?_⟩
  · intro eq
    have valid := ok.1
    rw [Program.valid,eq] at valid
    cases valid
  · cases ran : p.run with
    | none => rw [ran] at ok; cases ok.2
    | some pair =>
      obtain ⟨trace,after⟩ := pair
      rw [run] at ran
      obtain ⟨h,first,last⟩ := splitBind ran
      split at last
      · rename_i ready
        exact ⟨h,trace,after,loaded first,all_bound ready,checked last⟩
      · cases last

theorem Program.Success.first {p : Program} {helper} (ok : p.Success helper) :
    ∃ d ds h, p.classes = d::ds ∧ Evaluated empty d h ∧ d.Bound h ∧ d.Fresh empty h := by
  obtain ⟨_,nonempty,h,_,_,complete,_⟩ := ok
  cases cs : p.classes with
  | nil => exact False.elim (nonempty cs)
  | cons d ds =>
    rw [cs] at complete
    cases complete with
    | next evaluation _ =>
      refine ⟨_,_,_,rfl,evaluation,?_⟩
      obtain ⟨_,_,_,_,_,_,_,bound⟩ := evaluation
      exact bound

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success helper

theorem pass (helper : Bool) {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check helper = true) (strict : Bool) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,Program.success ok⟩
end JsProof.Test262.Classes.Grammar
