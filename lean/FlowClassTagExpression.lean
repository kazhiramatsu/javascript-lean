import FlowClassTagTransparent

/-! Each operand can recursively construct a value, allocate a
    wrapper, or invoke a getter. Keep the resulting heap for the
    enclosing expression. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag.TagFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str flag num)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def withId (x : Code V) (k : ObjectId → Code V) : Code V :=
  x.bind fun
    | .object id => k id
    | _ => .blocked "expected object"

theorem with_id {x : Code V} {k : ObjectId → Code V} {s : World} {f} {g : ObjectId → World → Option (V × World)}
    (first : effect x s = f)
    (next : ∀ i t, effect (k i) t = g i t) :
    effect (withId x k) s =
      (do
        let (.object i,t) ← f | none
        g i t) := by
  rw [withId,sequence,first]
  cases f with
  | none => rfl
  | some pair =>
    rcases pair with ⟨v,t⟩
    cases v with
    | object id => exact next id t
    | _ => rfl

def expression : Expr → Code V
  | .literal v => .done v
  | .slot x => variableAt x
  | .prototype n => .done (.object n.prototype)
  | .math => .done (.object ObjectLineage.mathId)
  | .json => .done (.object ObjectLineage.jsonId)
  | .intrinsic => builtin
  | .tagSymbol => .done (.symbol 0)
  | .blank => create ordinary
  | .emptyArray => freshObject .array
  | .regexp => freshObject .regexp
  | .arguments => create ordinary .args
  | .function fn => functionObject fn
  | .withMethod _ =>
    (functionObject .ordinary).bind fun f =>
    create (ordinary.put (key "toString") (.fresh f))
  | .poisoned => poison
  | .build newTarget n none => build newTarget n none
  | .build newTarget n (some x) =>
    (expression x).bind fun arg => build newTarget n (some arg)
  | .proxy input => withId (expression input) fun i => proxy i false none
  | .revocable input during => withId (expression input) fun i => proxy i true during
  | .ownParent input => withId (expression input) parent
  | .field input k => withId (expression input) fun i => access i k
  | .generator x => generatorObject x
  | .iterator input => (expression input).bind iteratorObject

theorem evaluated (e h) : effect (expression e) h = evaluate h e := by
  cases e with
  | slot x =>
    have seen := variable_effect x h
    unfold Reads at seen
    rw [expression,seen,evaluate]
    cases lookup h x <;> rfl
  | intrinsic =>
    have seen := builtin_effect h
    unfold Reads at seen
    rw [expression,seen,evaluate]
    cases intrinsic h <;> rfl
  | function fn => exact function_effect fn h
  | poisoned => exact poisoned_effect h
  | build newTarget n arg =>
    cases arg with
    | none => exact built newTarget n none h
    | some x =>
      rw [expression,sequence,evaluated x h,evaluate]
      cases evaluate h x with
      | none => rfl
      | some pair => cases pair; exact built _ _ _ _
  | proxy input =>
    rw [expression,evaluate]
    apply with_id (evaluated input h)
    exact fun i t => proxy_effect i false none t
  | revocable input during =>
    rw [expression,evaluate]
    apply with_id (evaluated input h)
    exact fun i t => proxy_effect i true during t
  | ownParent input =>
    rw [expression,evaluate]
    apply with_id (evaluated input h)
    exact parent_effect
  | field input k =>
    rw [expression,evaluate]
    apply with_id (evaluated input h)
    exact fun i t => accessed i k t
  | generator x => exact generator_effect x h
  | iterator input =>
    rw [expression,sequence,evaluated input h,evaluate]
    cases evaluate h input with
    | none => rfl
    | some pair => cases pair; exact iterator_effect _ _
  | _ => rfl

end JsProof.Test262.ObjectTag.TagFlow
