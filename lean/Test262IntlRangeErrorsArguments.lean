import Test262IntlRangeErrorsRealm

/-!
The finite classifier is a proof-producing summary of an argument
conversion. A separate theorem for every clock and every prior error
allocation relates the summary to its actual coercion in that heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRangeErrors
open Values Objects


open Objects.Intl.Endpoints
open Scene (V Store Clock Stable ops)

inductive Term where
  | literal (x : Datum)
  | symbol (description : Nat)
  | sharedSymbol
  | poison (text : Bool)
  | date | now
  deriving Repr, Lean.ToExpr, DecidableEq

def undef := Term.literal .undef
def Term.value (clock : Clock) (supply : Nat) : Term → V
  | .literal x => .primitive x
  | .symbol _ => .symbol (Symbols.firstFree + 1 + supply)
  | .sharedSymbol => .symbol Symbols.firstFree
  | .poison false => .object 17
  | .poison true => .object 18
  | .date => Scene.date
  | .now => Scene.now clock

theorem markerDistinct (clock : Clock) (supply n : Nat) :
    Term.value clock supply (.symbol n) ≠ Term.value clock supply .sharedSymbol := by
  intro eq
  have too : Symbols.firstFree + 1 + supply = Symbols.firstFree := Value.symbol.inj eq
  exact Nat.not_lt_of_ge (Nat.le_of_eq too) (Nat.lt_of_lt_of_le
    (Nat.lt_succ_self _) (Nat.le_add_right _ _))

theorem absent_iff (clock : Clock) (supply : Nat) (x : Term) :
    Term.value clock supply x = Value.undef ↔ x = undef := by
  cases x with
  | literal d => exact ⟨fun h => congrArg Term.literal (Value.primitive.inj h),
      fun h => congrArg Value.primitive (Term.literal.inj h)⟩
  | poison b => cases b <;> constructor <;> intro h <;> cases h
  | _ => constructor <;> intro h <;> cases h

inductive Action where
  | typeError
  | marker
  | success (bad : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

def grade : Option (Objects.Completion Measure) → Option Action
  | some .typeError => some .typeError
  | some (.normal v) => some (.success v.bad)
  | _ => none

def Term.plan (m : Method) : Term → Option Action
  | .literal v => grade (primitive m IntlLocaleRange.codec (.primitive v))
  | .symbol desc => if (NumberText.render (.ofNat desc)).isSome then some .typeError else none
  | .sharedSymbol => some .typeError
  | .poison _ => some .marker
  | .date | .now => if m.service = .dateTime then some (.success false) else none

def Accurate (m : Method) (clock : Clock) (h : Store) (v : V) : Action → Prop
  | .typeError => Converted m (ops clock) h v (.typeError,h)
  | .marker => Converted m (ops clock) h v (Scene.thrown h)
  | .success b => ∃ x, Converted m (ops clock) h v (.normal x,h) ∧ x.bad = b

variable {m : Method} {result : Action} {h : Store}

theorem data {d : Datum} (clock : Clock)
    (ok : grade (primitive m IntlLocaleRange.codec (.primitive d)) = some result) :
    Accurate m clock h (.primitive d) result := by
  have raw : Conversion.Exotic.Converts (ops clock).conversion (ops clock).toPrimitive h
      (some .number) (.primitive d) (.normal (.primitive d),h) := rfl
  cases got : primitive m IntlLocaleRange.codec (.primitive d) with
  | none => rw [got] at ok; cases ok
  | some out =>
    rw [got] at ok
    cases out with
    | typeError => cases ok; exact Strings.Coerced.value raw got
    | throwValue => cases ok
    | normal x => cases ok; exact ⟨x,Strings.Coerced.value raw got,rfl⟩

theorem symbol_error (clock : Clock) (m : Method) (i : SymbolId) :
    Accurate m clock h (.symbol i) .typeError := by
  cases m <;> exact Strings.coerce_iff.mp rfl

theorem time (clock : Clock) {v : V} (kind : m.service = .dateTime)
    (ok : Conversion.Exotic.Converts (ops clock).conversion (ops clock).toPrimitive h
      (some .number) v (.normal (Scene.now clock),h)) :
    Accurate m clock h v (.success false) := by
  refine ⟨.instant (.ofInt clock.milliseconds),Strings.Coerced.value ok ?_,?_⟩
  · rw [primitive,ite_eq_left kind]; rfl
  · rw [Measure.bad,Scene.exact]; rfl

theorem accurate {x : Term} (clock : Clock) (supply : Nat) (stable : Stable h)
    (ok : x.plan m = some result) : Accurate m clock h (Term.value clock supply x) result := by
  cases x with
  | literal d => exact data clock ok
  | sharedSymbol => cases ok; exact symbol_error ..
  | symbol n =>
    rw [Term.plan] at ok
    split at ok
    · cases ok; exact symbol_error ..
    · cases ok
  | poison text =>
    cases ok
    cases text with
    | false => exact Strings.Coerced.thrown (Scene.value_throws clock stable)
    | true => exact Strings.Coerced.thrown (Scene.text_throws clock stable)
  | date =>
    rw [Term.plan] at ok
    split at ok
    next kind => cases ok; exact time clock kind (Scene.unwrapped clock stable)
    next => cases ok
  | now =>
    rw [Term.plan] at ok
    split at ok
    next kind => cases ok; exact time clock kind rfl
    next => cases ok

end JsProof.Test262.IntlRangeErrors
