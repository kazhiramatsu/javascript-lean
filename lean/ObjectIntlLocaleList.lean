import ObjectIntlLanguage
import ObjectArrayDenseForEach
import ObjectStringConversion

/-!
CanonicalizeLocaleList failure paths, ECMA-402 §9.2.1.
A lone String is first promoted to a fresh singleton array. A literal
array instead survives ToObject by identity. Both paths capture length,
then access each dense element by HasProperty followed by Get. Every path
after the primary language 'en' is proved for *any* canonicalized result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Locales
open Values (Text)
open ArrayCallback.Dense (base buffer data)

inductive Error where
  | type | range | custom
  deriving Repr, Lean.ToExpr, DecidableEq

def english : Text := [101,110]
def text (v : Text) := Value.primitive (.text v)

def excluded : Value → Bool
  | .primitive (.text _) | .object _ => false
  | _ => true

theorem excludes {x} (h : excluded x = true) :
    (∀ s, x ≠ text s) ∧ (∀ i, x ≠ .object i) := by
  constructor
  · intro s eq; rw [eq] at h; cases h
  · intro i eq; rw [eq] at h; cases h

structure Invalid (s : Text) : Prop where
  defined : Strings.allowed s = true
  impossible : ¬ Language.Necessary s

def malformed (s : Text) := Strings.allowed s && Language.rejected s

theorem invalid {s : Text} (h : malformed s = true) : Invalid s :=
  ⟨(Bool.and_eq_true _ _ |>.mp h).1,Language.impossible (Bool.and_eq_true _ _ |>.mp h).2⟩

theorem Invalid.render {s} (h : Invalid s) (c : Strings.Codec) :
    c.asText (text s) = some (.normal s) := by
  change (if Strings.allowed s then some (Completion.normal s) else none) = _
  rw [h.defined]; rfl

variable {S : Type} {h : Heap S} {i k len : Nat} {v : Value} {xs : List Value}
  {call : Calls S} {proto : Option ObjectId}

structure Present (call : Calls S) (h : Heap S) (i k len : Nat) (v : Value) : Prop where
  below : k < len
  has : (base call).has h i (Assign.indexKey k) = some (.normal true,h)
  get : (base call).get h i (Assign.indexKey k) = some (.normal v,h)

theorem present (call : Calls S) (node : h.node i = some (buffer proto xs))
    (small : xs.length ≤ Arrays.maxLength) (idx : k < xs.length)
    (hit : Arrays.slot (xs.map some) k = some v) : Present call h i k xs.length v := by
  have bound : (xs.map some).length ≤ Arrays.maxLength := by
    rw [List.length_map];exact small
  have own : (buffer proto xs).own (Assign.indexKey k) = some (.fresh v) := by
    rw [buffer,Arrays.build_slot _ _ bound (Nat.lt_of_lt_of_le idx small),hit]; rfl
  exact ⟨idx,(data call node own).1,(data call node own).2⟩

/-- An unextended ASCII language has no script, region, variants or
singleton tokens. There is no locale data lookup in its syntax check. -/
structure Plain (tag : Text) : Prop where
  grammar : Language.language (Language.parts tag).1 = true
  noSuffix : (Language.parts tag).2 = []

inductive Steps (call : Calls S) (h : Heap S) (i len : Nat) (canonical : Text) :
    Nat → List Text → Error → Prop where
  | wrong {k seen v} : Present call h i k len v →
      (∀ s, v ≠ text s) → (∀ j, v ≠ .object j) → Steps call h i len canonical k seen .type
  | bad {k seen s} : Present call h i k len (text s) →
      (∀ c : Strings.Codec, c.asText (text s) = some (.normal s)) →
      (¬ Language.Necessary s) → Steps call h i len canonical k seen .range
  | first {k e} : Present call h i k len (text english) → Plain english →
      Steps call h i len canonical (k+1) [canonical] e → Steps call h i len canonical k [] e

structure Walk (call : Calls S) (h : Heap S) (i len : Nat) (error : Error) : Prop where
  original : ArraySearch.toObject (base call) h (.object i) = some (.normal i,h)
  size : (base call).get h i Assign.lengthKey =
    some (.normal (ArrayCallback.indexValue len),h)
  captured : ArraySearch.toLength (ArraySearch.truncate (.ofNat len)) = len
  steps : ∀ canonical, Steps call h i len canonical 0 [] error

structure ArrayFails (xs : List Value) (error : Error) : Prop where
  materialized : ∀ p, Arrays.literal p (xs.map some) = some (buffer p xs)
  walk : ∀ {S : Type} (call : Calls S) {h : Heap S} {i p},
    h.node i = some (buffer p xs) → Walk call h i xs.length error

theorem failure {error} (bound : xs.length ≤ Arrays.maxLength)
    (exec : ∀ {S : Type} (call : Calls S) {h : Heap S} {i p},
      h.node i = some (buffer p xs) →
        ∀ canon, Steps call h i xs.length canon 0 [] error) : ArrayFails xs error := by
  refine ⟨fun p => ?_,fun {_} call {_ _ _} node => ⟨rfl,?_,ArraySearch.length_nat
    (Nat.le_trans bound (by decide)),exec call node⟩⟩
  · rw [Arrays.literal,List.length_map,ite_eq_left bound]; rfl
  · exact (data call node (key:=Assign.lengthKey) (x:=ArrayCallback.indexValue xs.length)
      (w:=true) (e:=false) (c:=false) rfl).2

theorem wrong {x} (bad : excluded x = true) : ArrayFails [x] .type :=
  failure (by change 1 ≤ Arrays.maxLength;decide) (fun {_} call {_ _ _} node _ =>
    .wrong (present call node (by change 1 ≤ Arrays.maxLength; decide)
      (by change 0 < 1; decide) rfl) (excludes bad).1 (excludes bad).2)

theorem Invalid.one {s} (bad : Invalid s) : ArrayFails [text s] .range :=
  failure (by change 1 ≤ Arrays.maxLength;decide) (fun {_} call {_ _ _} node _ =>
    .bad (present call node (by change 1 ≤ Arrays.maxLength; decide)
      (by change 0 < 1; decide) rfl) bad.render bad.impossible)

theorem Invalid.two {s} (bad : Invalid s) : ArrayFails [text english,text s] .range :=
  failure (by change 2 ≤ Arrays.maxLength;decide) (fun {_} call {_ _ _} node _ =>
    .first (present call node (by change 2 ≤ Arrays.maxLength; decide)
      (by change 0 < 2; decide) rfl) ⟨rfl,rfl⟩
      (.bad (present call node (by change 2 ≤ Arrays.maxLength; decide)
      (by change 1 < 2; decide) rfl) bad.render bad.impossible))

end JsProof.Objects.Intl.Locales
