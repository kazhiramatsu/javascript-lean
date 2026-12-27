import Test262PromiseTrySyntax

/-!
With immutable ordinary prototypes and no own constructor field the nearest constructor and the complete instanceof chain are distinct observations. The saved executor is callable. The initial captured variable is null.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTry
open AsyncPromiseTry (Family)
open Values (Number Text)

def prototypes : Family → List Family
  | .base => [.base]
  | .sub => [.sub,.base]

def inherited (actual : Family) := (prototypes actual).head?

def onChain (actual target : Family) := (prototypes actual).contains target

theorem nearest (x : Family) : inherited x = some x := by cases x <;> rfl

theorem has_instance (actual target : Family) :
    onChain actual target = actual.instanceOf target := by
  cases actual <;> cases target <;> rfl

theorem instance_iff (actual target : Family) :
    onChain actual target = true ↔ actual = target ∨ actual = .sub ∧ target = .base := by
  rw [has_instance,Family.instance_iff]

def inspect (k : Family) (i : Inspect) : List Bool :=
  [decide (inherited k = some i.constructor),onChain k i.target == i.positive]

theorem inspect_iff (k : Family) (i : Inspect) :
    (inspect k i).all id = true ↔ k = i.constructor ∧ k.instanceOf i.target = i.positive := by
  rw [inspect,nearest,has_instance]
  change (decide (some k = some i.constructor) && ((k.instanceOf i.target == i.positive) && true)) = true ↔ _
  rw [Bool.and_eq_true,Bool.and_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨fun h => ⟨Option.some.inj h.1,h.2⟩,fun h => ⟨congrArg some h.1,h.2⟩⟩

def typeOf : Option Executor → Text
  | some _ => [102,117,110,99,116,105,111,110]
  | none => [111,98,106,101,99,116]

def counter (s : State) (c : Capture) : List Bool :=
  [decide (Number.ofNat s.count = Number.ofNat c.count),decide (typeOf s.saved = c.kind)]

theorem counter_iff (s : State) (c : Capture) (small : s.count ≤ 2^53)
    (literal : c.count ≤ 2^53) :
    (counter s c).all id = true ↔ s.count = c.count ∧ typeOf s.saved = c.kind := by
  change (decide (Number.ofNat s.count = Number.ofNat c.count) &&
    (decide (typeOf s.saved = c.kind) && true)) = true ↔ _
  rw [Bool.and_eq_true,Bool.and_true,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun h => ⟨Number.natural_injective small literal h.1,h.2⟩,
    fun h => ⟨congrArg Number.ofNat h.1,h.2⟩⟩

end JsProof.Test262.PromiseTry
