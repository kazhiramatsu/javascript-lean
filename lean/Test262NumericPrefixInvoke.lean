import Test262NumericPrefixInteger
import ObjectStringConversion
import Test262Lex

/-!
Global parseFloat and parseInt operate on the ToString result.
Only parseInt converts the second argument, using exactly the heap left
after ToString. Abrupt conversion never invokes a later hook.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericPrefix
open JsProof.Values JsProof.Objects

abbrev V := JsProof.Objects.Value

inductive Op where
  | floating | integer
  deriving Repr,DecidableEq,Lean.ToExpr

def Op.name : Op → String
  | .floating => "parseFloat"
  | .integer => "parseInt"

variable {S : Type}

def resumeRead (ops : Strings.Ops S) (p : Policy) (op : Op) (r : V) (s : Text) (t : Heap S) :
    Option (Outcome S Number) := do
  match op with
  | .floating => (parseFloat s).map fun y => (.normal y,t)
  | .integer =>
    let a ← Strings.toNumber ops t r
    a.bind fun radix u => (parseInt p s radix).map fun y => (.normal y,u)

def run (ops : Strings.Ops S) (p : Policy) (op : Op) (h : Heap S) (x r : V) :
    Option (Outcome S Number) := do
  let a ← Strings.toText ops h x
  a.bind (resumeRead ops p op r)

abbrev Stringified (ops : Strings.Ops S) (h : Heap S) (v : V) (o : Outcome S Text) :=
  Strings.Coerced ops h v .string ops.codec.asText o

abbrev CoercedRadix (ops : Strings.Ops S) (h : Heap S) (v : V) (o : Outcome S Number) :=
  Strings.Coerced ops h v .number ops.codec.asNumber o

inductive ReadNumber (ops : Strings.Ops S) (p : Policy) (r : V) (s : Text) (t : Heap S) :
    Op → Outcome S Number → Prop where
  | floating : Floating s y → ReadNumber ops p r s t .floating (.normal y,t)
  | integer : CoercedRadix ops t r (.normal radix,u) → Integer p s radix y →
      ReadNumber ops p r s t .integer (.normal y,u)
  | denied : CoercedRadix ops t r (.typeError,u) → ReadNumber ops p r s t .integer (.typeError,u)
  | threw : CoercedRadix ops t r (.throwValue e,u) → ReadNumber ops p r s t .integer (.throwValue e,u)

inductive Invoked (ops : Strings.Ops S) (p : Policy) (op : Op) (h : Heap S) (x r : V) :
    Outcome S Number → Prop where
  | denied : Stringified ops h x (.typeError,t) → Invoked ops p op h x r (.typeError,t)
  | threw : Stringified ops h x (.throwValue e,t) → Invoked ops p op h x r (.throwValue e,t)
  | resume : Stringified ops h x (.normal s,t) → ReadNumber ops p r s t op out →
      Invoked ops p op h x r out

variable {ops : Strings.Ops S} {h t : Heap S} {p : Policy}
  {op : Op} {x r e : V} {out : Outcome S Number} {s : Text}

theorem resume_iff : resumeRead ops p op r s t = some out ↔ ReadNumber ops p r s t op out := by
  constructor
  · intro ok
    cases op with
    | floating =>
      rw [resumeRead] at ok
      cases found : parseFloat s with
      | none => rw [found] at ok; cases ok
      | some y => rw [found] at ok; cases ok; exact .floating (parseFloat_iff.mp found)
    | integer =>
      obtain ⟨⟨c,u⟩,hit,next⟩ := Assign.bind_some_iff.mp ok
      have ready := Strings.coerce_iff.mp hit
      cases c with
      | typeError => cases next; exact .denied ready
      | throwValue _ => cases next; exact .threw ready
      | normal radix =>
        dsimp only [Outcome.bind] at next
        cases found : parseInt p s radix with
        | none => rw [found] at next; cases next
        | some y => rw [found] at next; cases next; exact .integer ready (parseInt_iff.mp found)
  · intro ok
    cases ok with
    | floating h => rw [resumeRead,parseFloat_iff.mpr h];rfl
    | denied h | threw h => rw [resumeRead,Strings.toNumber,Strings.coerce_iff.mpr h];rfl
    | integer h value =>
      rw [resumeRead,Strings.toNumber,Strings.coerce_iff.mpr h]
      dsimp only [Bind.bind,Option.bind,Outcome.bind]
      rw [parseInt_iff.mpr value]
      rfl

theorem invoked_iff : run ops p op h x r = some out ↔ Invoked ops p op h x r out := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,hit,next⟩ := Assign.bind_some_iff.mp ok
    have ready := Strings.coerce_iff.mp hit
    cases c with
    | typeError => cases next;exact .denied ready
    | throwValue _ => cases next;exact .threw ready
    | normal _ => exact .resume ready (resume_iff.mp next)
  · intro ok
    cases ok with
    | denied h | threw h => rw [run,Strings.toText,Strings.coerce_iff.mpr h];rfl
    | resume h next => rw [run,Strings.toText,Strings.coerce_iff.mpr h];exact resume_iff.mpr next

theorem Invoked.unique (a : Invoked ops p op h x r out) (b : Invoked ops p op h x r other) :
    out = other := Option.some.inj ((invoked_iff.mpr a).symm.trans (invoked_iff.mpr b))

theorem Invoked.every (a : Invoked ops reject op h x r out) (p : Policy) :
    Invoked ops p op h x r out := by
  cases a with
  | denied e => exact .denied e
  | threw e => exact .threw e
  | resume step sub =>
    refine .resume step ?_
    cases sub with
    | floating f => exact .floating f
    | denied e => exact .denied e
    | threw e => exact .threw e
    | integer radix i => exact .integer radix (parseInt_iff.mp (no_approximation (parseInt_iff.mpr i) p))

theorem thrown : run ops p op h x r = some (.throwValue e,t) ↔
    Stringified ops h x (.throwValue e,t) ∨
    (op = .integer ∧ ∃ s u, Stringified ops h x (.normal s,u) ∧ CoercedRadix ops u r (.throwValue e,t)) := by
  rw [invoked_iff]
  constructor
  · intro ok
    cases ok with
    | threw err => exact .inl err
    | resume step sub => cases sub with | threw err => exact .inr ⟨rfl,_,_,step,err⟩
  · rintro (err|⟨rfl,_,_,step,err⟩)
    · exact .threw err
    · exact .resume step (.threw err)

theorem normalized (ok : Invoked ops p op h (.primitive a) (.primitive b) (.normal y,t)) :
    t = h := by
  cases ok with
  | resume text sub =>
    cases text with
    | value first _ =>
      cases first
      cases sub with
      | floating _ => rfl
      | integer rad _ => cases rad with | value second _ => cases second; rfl

end JsProof.Test262.NumericPrefix
