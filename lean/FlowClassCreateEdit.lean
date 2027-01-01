import FlowClassCreateExpression
import FlowClassRemove

/-! Resolve each binding before evaluating the descriptor or RHS.
    Both Set and ToPropertyDescriptor use the script's dispatcher. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectCreate.CreateFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open ObjectLineage (builtin objectParent functionParent mathId jsonId globalId extraPrototype)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)

def define (b : Base) (k : Key) (desc : Expr) : Code Unit :=
  (base b).bind fun id =>
  (expression desc).bind fun d =>
  .read fun t =>
  (Flow.DescriptorEffect.define .object hooks fire t.nodes.length (.object id) k d).bind fun
    | .normal result => insist (decide (result = .object id)) (.done ())
    | _ => .blocked "definition failed"

theorem defined (b k desc h) :
    effect (define b k desc) h = (phase h (.define b k desc)).map receipt := by
  rw [define,sequence,base_effect,phase]
  cases address h b with
  | none => rfl
  | some id =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,expression_effect]
    cases evaluate h desc with
    | none => rfl
    | some pair =>
      rcases pair with ⟨d,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [effect,sequence,effect_of_implements (Flow.DescriptorEffect.define_iff dispatch ..)]
      cases Objects.Properties.defineProperty .object hooks t t.nodes.length (.object id) k d with
      | none => rfl
      | some pair =>
        rcases pair with ⟨r,u⟩
        cases r with
        | normal v =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          cases decide (v = .object id) <;> rfl
        | _ => rfl

def set (b : Base) (k : Key) (rhs : Expr) : Code Unit :=
  (base b).bind fun id =>
  .read fun h =>
  insist (decide (k ≠ key "prototype") || callable h id) <|
  (expression rhs).bind fun v =>
  .read fun t =>
  (Flow.OrdinaryAccess.set fire id k v (.object id) t.nodes.length).bind fun
    | .normal true => .done ()
    | _ => .blocked "assignment failed"

theorem set_effect (b k rhs h) :
    effect (set b k rhs) h = (phase h (.assign b k rhs)).map receipt := by
  rw [set,sequence,base_effect,phase]
  cases address h b with
  | none => rfl
  | some id =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [effect]
    cases decide (k ≠ key "prototype") || callable h id with
    | false => rfl
    | true =>
      rw [show (guard true : Option Unit) = some () from rfl]
      dsimp only [Option.bind_some,insist]
      rw [ite_eq_left rfl,sequence,expression_effect]
      cases evaluate h rhs with
      | none => rfl
      | some pair =>
        rcases pair with ⟨v,t⟩
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [effect,sequence,effect_of_implements (Flow.OrdinaryAccess.set_iff dispatch ..)]
        cases Objects.set hooks.call t id k v (.object id) t.nodes.length with
        | none => rfl
        | some pair => rcases pair with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl

def remove (b : Base) (k : Key) : Code Unit :=
  (base b).bind fun id =>
  (Flow.OrdinaryAccess.remove id k).bind fun
    | .normal true => .done ()
    | _ => .blocked "delete failed"

theorem removed (b k h) :
    effect (remove b k) h = (phase h (.remove b k)).map receipt := by
  rw [remove,sequence,base_effect,phase]
  cases address h b with
  | none => rfl
  | some id =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,effect_of_implements (Flow.OrdinaryAccess.remove_iff ..)]
    cases Test262.Properties.delete h id k with
    | none => rfl
    | some pair => rcases pair with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl

end JsProof.Test262.ObjectCreate.CreateFlow
