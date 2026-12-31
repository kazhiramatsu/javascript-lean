import ObjectIntlCollatorPunct
import ObjectIntlCollatorSortCall

/-!
Separate locale-dependent weights from the optional magnitude chosen
by an implementation. The specification does not generally constrain a
negative locale-comparison result to equal -1.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorPunct
set_option exponentiation.threshold 4096
open Values (Text Number)
open CollatorSort (Order beforeOrEqual)

inductive Mark where
  | space | star
  deriving Repr, DecidableEq, Lean.ToExpr

def Mark.input : Mark → Text
  | .space => [32]
  | .star => [42]

def expected (ignore : Bool) := if ignore then Number.ofNat 0 else Number.ofInt (-1)

structure Data where
  defaults : Defaults
  instanceAt : Language → Bool → Order

/-- Only the empty string versus U+0020 and U+002A in these requests.
Do not infer this ordering from Unicode General_Category alone. -/
structure Weights (o : Order) (mark : Mark) (ignore : Bool) : Prop where
  lower : beforeOrEqual o.compare [] mark.input = true
  equalIfIgnored : beforeOrEqual o.compare mark.input [] = ignore

/-- Numerical convention for this finite domain, including SameValue's
distinction of +0 and -0. Positive magnitudes do not matter here. -/
structure Scale (n : Number) : Prop where
  earlier : n.lt (Number.ofNat 0) = true → n = Number.ofInt (-1)
  tied : n.le (Number.ofNat 0) = true → n.lt (Number.ofNat 0) = false → n = Number.ofNat 0

def Convention (d : Data) :=
  ∀ l ignored mark, let o := d.instanceAt l ignored
    Weights o mark ignored ∧ Scale (o.compare [] mark.input)

theorem score {o mark ignore} (weight : Weights o mark ignore)
    (scale : Scale (o.compare [] mark.input)) : o.compare [] mark.input = expected ignore := by
  have result := o.sign [] mark.input
  rw [weight.equalIfIgnored] at result
  cases ignore with
  | false => exact scale.earlier result
  | true => exact scale.tied weight.lower result

structure Checked (d : Data) (l : Language) (v : Option Bool) : Prop where
  input : Supplied v
  output : Returned (selected d.defaults l v)
  assertions : ∀ mark : Mark, let b := selected d.defaults l v
    let o := d.instanceAt l b
    ∀ (ops : Strings.Ops Unit) h receiver,
      CollatorSort.invoke ops h o receiver (Compare.text []) (Compare.text mark.input) =
        some (.normal (expected b),h) ∧
      (o.compare [] mark.input).sameValue (expected b) = true

theorem checked {d : Data} (ready : Convention d) (l v) : Checked d l v := by
  refine ⟨supplied _,ResultField.fresh ..,?_⟩
  intro mark b o ops h receiver
  have yes : o.compare [] mark.input = expected b :=
    score (ready l b mark).1 (ready l b mark).2
  have allowed : Strings.allowed mark.input = true := by cases mark <;> rfl
  constructor
  · rw [CollatorSort.invoke,Compare.asText (s:=[]) rfl]
    change Outcome.after (Strings.toText ops h (Compare.text mark.input)) _ = _
    rw [Compare.asText allowed]
    change some (Completion.normal (o.compare [] mark.input),h) = _
    rw [yes]
  · rw [yes,Number.sameValue,decide_eq_true_eq]

theorem outside : (Number.ofInt (-2)).lt (Number.ofNat 0) = true ∧
    ¬ Scale (Number.ofInt (-2)) := by
  refine ⟨rfl,fun s => ?_⟩
  exact (by decide : Number.ofInt (-2) ≠ Number.ofInt (-1)) (s.earlier rfl)

end JsProof.Objects.Intl.CollatorPunct
