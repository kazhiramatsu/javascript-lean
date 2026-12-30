import Test262OperatorReferenceRead
import ObjectCompoundProperty

/-!
ECMA-262 2025 sections 13.3.3 and 6.2.5.5. Reuse the two stages of
the shared computed reference machine, stopping before any write or RHS.
Access is universal in the heap, poison object, getter and conversion hooks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorReference
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Values (Text)

open JsProof.Objects
open JsProof.Objects.Compound.Property (Hooks Expression Location)
abbrev Obj := Objects.Value
variable {S : Type}

def Base.value : Base → Obj
  | .null => .primitive .null
  | .undef => .undef

def readAt (ops : Hooks S) (base index : Expression S) (h : Heap S) :
    Option (Outcome S (Location × Obj)) :=
  Objects.Compound.chain (Objects.Compound.Property.resolve base index h) fun raw t =>
    Objects.Compound.Property.read ops t raw

/-- The key expression runs first. A nullish base then fails before
    ToPropertyKey. In particular a throwing toString hook is unreachable. -/
theorem before_key {base index : Expression S} {h t u : Heap S} {b v : Obj}
    (ops : Hooks S) (first : base h = some (.normal b,t))
    (second : index t = some (.normal v,u)) (bad : Lineage.Nullish b) :
    readAt ops base index h = some (.typeError,u) := by
  have e : Objects.Compound.Property.resolve base index h = some (.normal (b,v),u) :=
    Objects.Compound.Property.resolve_iff.mpr (.normal first (.normal second rfl))
  unfold readAt
  rw [e]
  change Objects.Compound.Property.read ops u (b,v) = _
  apply Objects.Compound.Property.read_iff.mpr
  rcases bad with rfl | rfl <;> exact .failed rfl

theorem abrupt_index {base index : Expression S} {h t u : Heap S} {b e : Obj}
    (ops : Hooks S) (first : base h = some (.normal b,t))
    (second : index t = some (.throwValue e,u)) :
    readAt ops base index h = some (.throwValue e,u) := by
  have r : Objects.Compound.Property.resolve base index h = some (.throwValue e,u) :=
    Objects.Compound.Property.resolve_iff.mpr (.normal first (.thrown second))
  unfold readAt
  rw [r]
  rfl

theorem abrupt_base {base : Expression S} {h t : Heap S} {e : Obj}
    (ops : Hooks S) (first : base h = some (.throwValue e,t)) (index : Expression S) :
    readAt ops base index h = some (.throwValue e,t) := by
  have r : Objects.Compound.Property.resolve base index h = some (.throwValue e,t) :=
    Objects.Compound.Property.resolve_iff.mpr (.thrown first)
  unfold readAt
  rw [r]
  rfl

def constant (v : Obj) : Expression S := fun h => some (.normal v,h)

def Access (a : Read) :=
  ∀ {T : Type} (ops : Hooks T) (h : Heap T) (prop : Obj),
    readAt ops (constant a.base.value) (constant prop) h = some (.typeError,h)

theorem catches (a : Read) : Access a := by
  intro T ops h prop
  apply before_key ops (t := h) (b := a.base.value) (v := prop) rfl rfl
  cases a.base
  · exact .inr rfl
  · exact .inl rfl

def ownKey : Key := .string ((bytes "toString").map Char.toNat)

def poisonObject (prototype fn : ObjectId) : Object :=
  {prototype := some prototype,properties := [(ownKey,.fresh (.object fn))]}

/-- A concrete poisoned receiver is an instance of the general result.
    The function already created for the object literal can have any
    behavior. Allocation precedes the observed TypeError. -/
theorem poison_skipped (a : Read) (ops : Hooks S) (h : Heap S) (proto fn : ObjectId) :
    let made := h.allocate (poisonObject proto fn)
    made.2.node made.1 = some (poisonObject proto fn) ∧
    (poisonObject proto fn).own ownKey = some (.data (.object fn) true true true) ∧
    readAt ops (constant a.base.value) (constant (.object made.1)) made.2 =
      some (.typeError,made.2) := by
  exact ⟨h.node_allocate _,rfl,catches a ops _ _⟩

end JsProof.Test262.OperatorReference
