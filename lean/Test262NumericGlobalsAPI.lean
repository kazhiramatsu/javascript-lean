import ObjectStringConversion
import Test262Number
import Test262NumericTextRules
import ObjectRules

/-!
ECMA-262 2025 §§19.2.2–3. These global functions perform ToNumber first. Exotic access and calls, ordinary fallback, abrupt completion and the final heap come from ObjectStringConversion. Failure to model a conversion is distinct from either a false predicate or a TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericGlobals
open JsProof.Values JsProof.Objects
open JsProof.Test262.NumericGlobals
abbrev V := JsProof.Objects.Value

inductive Predicate where
  | finite | nan
  deriving Repr, DecidableEq, Lean.ToExpr

def Predicate.name : Predicate → String
  | .finite => "isFinite"
  | .nan => "isNaN"

def Predicate.inspect (p : Predicate) (n : Number) : Bool :=
  match p with
  | .finite => NumberOps.isFinite (.number n)
  | .nan => NumberOps.isNaN (.number n)

def argument : List V → V
  | [] => .undef
  | v::_ => v

variable {S : Type} {ops : Strings.Ops S} {p : Predicate} {h : Heap S} {args : List V}
  {out : Outcome S Bool}

def run (ops : Strings.Ops S) (p : Predicate) (h : Heap S) (args : List V) :
    Option (Outcome S Bool) :=
  (Strings.toNumber ops h (argument args)).map (Outcome.map p.inspect)

abbrev Numeric (ops : Strings.Ops S) (h : Heap S) (args : List V) (out : Outcome S Number) :=
  Strings.Coerced ops h (argument args) .number ops.codec.asNumber out

inductive Invoked (ops : Strings.Ops S) (p : Predicate) (h : Heap S) (args : List V) :
    Outcome S Bool → Prop where
  | normal : Numeric ops h args (.normal n,t) → Invoked ops p h args (.normal (p.inspect n),t)
  | typeError : Numeric ops h args (.typeError,t) → Invoked ops p h args (.typeError,t)
  | thrown : Numeric ops h args (.throwValue e,t) → Invoked ops p h args (.throwValue e,t)

variable {e : V} {t : Heap S}

theorem invoked_iff : run ops p h args = some out ↔ Invoked ops p h args out := by
  unfold run Strings.toNumber
  constructor
  · intro yes
    cases hit : Strings.coerce ops h (argument args) .number ops.codec.asNumber with
    | none => rw [hit] at yes; cases yes
    | some res =>
      rw [hit] at yes
      cases yes
      obtain ⟨c,t⟩ := res
      have step := Strings.coerce_iff.mp hit
      cases c with
      | normal _ => exact .normal step
      | typeError => exact .typeError step
      | throwValue _ => exact .thrown step
  · intro step
    cases step with
    | normal a | typeError a | thrown a => rw [Strings.coerce_iff.mpr a];rfl

theorem Invoked.unique (one : Invoked ops p h args a) (two : Invoked ops p h args b) : a = b :=
  Option.some.inj ((invoked_iff.mpr one).symm.trans (invoked_iff.mpr two))

theorem boolean :
    run ops p h args = some (.normal b,t) ↔
      ∃ n, Numeric ops h args (.normal n,t) ∧ p.inspect n = b := by
  rw [invoked_iff]
  constructor
  · intro call
    cases call with | normal a => exact ⟨_,a,rfl⟩
  · rintro ⟨n,ok,rfl⟩
    exact .normal ok

theorem finite_iff :
    run ops .finite h args = some (.normal true,t) ↔
      ∃ n, Numeric ops h args (.normal n,t) ∧ ∃ a b, NumberOps.Ratio (.number n) a b := by
  rw [boolean]
  exact exists_congr fun n => and_congr Iff.rfl (NumberOps.isFinite_ratio (.number n))

theorem nan_iff :
    run ops .nan h args = some (.normal true,t) ↔ Numeric ops h args (.normal .nan,t) := by
  rw [boolean]
  constructor
  · rintro ⟨n,input,result⟩
    have eq := (NumberOps.isNaN_iff (.number n)).mp result
    cases eq
    exact input
  · exact fun input => ⟨_,input,rfl⟩

theorem raised :
    run ops p h args = some (.throwValue e,t) ↔ Numeric ops h args (.throwValue e,t) := by
  rw [invoked_iff]
  constructor
  · intro call;cases call with | thrown a => exact a
  · exact Invoked.thrown

theorem denied :
    run ops p h args = some (.typeError,t) ↔ Numeric ops h args (.typeError,t) := by
  rw [invoked_iff]
  constructor
  · intro call;cases call with | typeError a => exact a
  · exact Invoked.typeError

theorem numeric_text (codec : ops.codec.parse = NumericText.toNumber) :
    run ops p h [.primitive (.text s)] = some (.normal b,h) ↔
      ∃ n, NumericText.Converts s n ∧ p.inspect n = b := by
  rw [boolean]
  apply exists_congr
  intro n
  refine and_congr ?_ Iff.rfl
  rw [← NumericText.toNumber_iff]
  unfold Numeric
  rw [← Strings.coerce_iff]
  change (((ops.codec.parse s).map Objects.Completion.normal).map fun r => (r,h)) =
    some (.normal n,h) ↔ _
  rw [codec]
  cases NumericText.toNumber s with
  | none => exact by constructor <;> intro x <;> cases x
  | some m => exact by constructor <;> intro x <;> cases x <;> rfl

theorem missing (ops : Strings.Ops S) (p : Predicate) (h : Heap S) :
    run ops p h [] = some (.normal (p.inspect .nan),h) := rfl

theorem symbol (ops : Strings.Ops S) (p : Predicate) (h : Heap S) (sym : SymbolId) (args : List V) :
    run ops p h (.symbol sym::args) = some (.typeError,h) := rfl

theorem bigint (ops : Strings.Ops S) (p : Predicate) (h : Heap S) (n : Int) (args : List V) :
    run ops p h (.primitive (.big n)::args) = some (.typeError,h) := rfl

end JsProof.Test262.NumericGlobals
