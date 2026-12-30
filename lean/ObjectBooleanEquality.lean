import ObjectStringConversion

/-! ECMA-262 §7.2.13, the object/Boolean branches when ToPrimitive
produces a Number or throws. The Boolean is converted first. Both
operand orders use the default hint and preserve the conversion heap. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
namespace JsProof.Objects.LooseBoolean
open Values (Number)
open Conversion (Operations)
open Conversion.Exotic (Converts)

def number (b : Bool) := if b then Number.ofNat 1 else Number.posZero

theorem converted (ops : Strings.Ops S) (h : Heap S) (b : Bool) :
    Strings.toNumber ops h (.primitive (.flag b)) = some (.normal (number b),h) := by
  cases b <;> rfl

def equal (left b : Bool) (n : Number) :=
  if left then (number b).strictEqual n else n.strictEqual (number b)

theorem flipped {a b : Number} (h : a.strictEqual b = true) : b.strictEqual a = true := by
  rw [Number.strictEqual_iff] at h ⊢
  refine ⟨h.2.1,h.1,?_⟩
  rcases h.2.2 with same | ⟨left,right⟩ | ⟨left,right⟩
  · exact .inl same.symm
  · exact .inr (.inr ⟨right,left⟩)
  · exact .inr (.inl ⟨right,left⟩)

theorem symmetric (b : Bool) (n : Number) : equal true b n = equal false b n :=
  Bool.eq_iff_iff.mpr ⟨flipped,flipped⟩

variable {S : Type}

def finish (left b : Bool) : Outcome S Value → Option (Outcome S Bool)
  | (.typeError,h) => some (.typeError,h)
  | (.throwValue e,h) => some (.throwValue e,h)
  | (.normal (.primitive (.number n)),h) => some (.normal (equal left b n),h)
  | _ => none

def run (ops : Operations S) (sym : SymbolId) (h : Heap S) (i : ObjectId)
    (left b : Bool) :=
  (Conversion.Exotic.run ops sym h none (.object i)).bind (finish left b)

inductive Steps (ops : Operations S) (sym : SymbolId) (h : Heap S) (i : ObjectId)
    (left b : Bool) : Outcome S Bool → Prop where
  | normal : (∀ codecs, Strings.toNumber codecs h (.primitive (.flag b)) =
        some (.normal (number b),h)) →
      Converts ops sym h none (.object i) (.normal (.primitive (.number n)),t) →
      Steps ops sym h i left b (.normal (equal left b n),t)
  | error : Converts ops sym h none (.object i) (.typeError,t) →
      Steps ops sym h i left b (.typeError,t)
  | raised : Converts ops sym h none (.object i) (.throwValue e,t) →
      Steps ops sym h i left b (.throwValue e,t)

variable {ops : Operations S} {sym : SymbolId} {h : Heap S} {i : ObjectId}
  {left b : Bool} {out other : Outcome S Bool}

theorem run_iff : run ops sym h i left b = some out ↔ Steps ops sym h i left b out := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,ran,last⟩ := Assign.bind_some_iff.mp ok
    have first := Conversion.Exotic.run_iff.mp ran
    cases c with
    | typeError => cases last; exact .error first
    | throwValue => cases last; exact .raised first
    | normal v =>
      cases v with
      | primitive p =>
        cases p with
        | number => cases last; exact .normal (fun codecs => converted codecs _ _) first
        | _ => cases last
      | _ => cases last
  · intro steps
    cases steps with
    | normal _ first | error first | raised first =>
      rw [run,Conversion.Exotic.run_iff.mpr first]
      rfl

theorem Steps.unique (a : Steps ops sym h i left b out)
    (b' : Steps ops sym h i left b other) : out = other :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b'))

theorem reverse (a : Steps ops sym h i true b out) : Steps ops sym h i false b out := by
  cases a with
  | error first => exact .error first
  | raised first => exact .raised first
  | normal prior first => rw [symmetric]; exact .normal prior first

end JsProof.Objects.LooseBoolean
