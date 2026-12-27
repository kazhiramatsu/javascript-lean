import Test262CompoundRun

/-!
An update can contribute an expression result only after the complete
assignment derivation has reached normal completion. Check statements
consume that result and pass the resulting heap to subsequent commands.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Compound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions Arithmetic)
open ObjectBox (World State Brand lookup put)

inductive Evaluates (h : World) : Expr → V → World → Prop where
  | operand : evaluate h arg = some (v,t) → Evaluates h (.operand arg) v t
  | isNaN : testNaN h x = some v → Evaluates h (.isNaN x) v h
  | update : Objects.Compound.Executes (actions x arg) op h (.normal v,t) →
      Evaluates h (.update x op arg) v t

inductive Step (h : World) : Command → World → Prop where
  | declare : Step h (.declare x) h
  | assign : (ObjectBox.lookup h x).isSome = true → Evaluates h expr v t →
      Step h (.assign decl x expr) (put t x v)
  | evaluate : Evaluates h e v t → Step h (.evaluate e) t
  | sameBinding : Evaluates h e v t → ObjectBox.lookup t x = some v →
      Step h (.sameBinding e x) t
  | check {comp : Comparison} : Evaluates h e v t → comp.test v expected = true →
      Step h (.check comp e expected) t

variable {h t : World} {e : Expr} {c : Command} {v : V}

theorem evaluate_iff : evaluateExpr h e = some (v,t) ↔ Evaluates h e v t := by
  constructor
  · intro ok
    cases e with
    | operand => exact .operand ok
    | isNaN x =>
      rw [evaluateExpr] at ok
      obtain ⟨_,read,done⟩ := unpack ok
      cases done
      exact .isNaN read
    | update x op arg =>
      rw [evaluateExpr] at ok
      obtain ⟨⟨out,_⟩,hit,done⟩ := unpack ok
      cases out <;> cases done
      exact .update (Objects.Compound.run_iff.mp hit)
  · intro proof
    cases proof with
    | operand read => exact read
    | isNaN read => rw [evaluateExpr,read]; rfl
    | update run => rw [evaluateExpr,Objects.Compound.run_iff.mpr run]; rfl

theorem step_iff : step h c = some t ↔ Step h c t := by
  constructor
  · intro ok
    cases c with
    | declare => cases ok; exact .declare
    | assign =>
      rw [step] at ok
      obtain ⟨_,present,ok⟩ := unpack ok
      obtain ⟨⟨_,_⟩,hit,done⟩ := unpack ok
      cases done
      exact .assign (guarded present) (evaluate_iff.mp hit)
    | evaluate =>
      rw [step] at ok
      obtain ⟨⟨_,_⟩,hit,done⟩ := unpack ok
      cases done
      exact .evaluate (evaluate_iff.mp hit)
    | sameBinding =>
      rw [step] at ok
      obtain ⟨⟨_,_⟩,hit,ok⟩ := unpack ok
      obtain ⟨_,matched,done⟩ := unpack ok
      cases done
      exact .sameBinding (evaluate_iff.mp hit) (of_decide_eq_true (guarded matched))
    | check =>
      rw [step] at ok
      obtain ⟨⟨_,_⟩,hit,ok⟩ := unpack ok
      obtain ⟨_,matched,done⟩ := unpack ok
      cases done
      exact .check (evaluate_iff.mp hit) (guarded matched)
  · intro proof
    cases proof with
    | declare => rfl
    | assign present hit => rw [step,present,evaluate_iff.mpr hit]; rfl
    | evaluate hit => rw [step,evaluate_iff.mpr hit]; rfl
    | sameBinding hit matched =>
      rw [step,evaluate_iff.mpr hit]
      dsimp only [bind, Option.bind]
      rw [decide_eq_true matched]; rfl
    | check hit matched =>
      rw [step,evaluate_iff.mpr hit]
      dsimp only [bind, Option.bind]
      rw [matched]; rfl
end JsProof.Test262.Compound
