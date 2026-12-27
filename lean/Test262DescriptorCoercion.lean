import Test262DescriptorOperations
import Test262NumberTextRational
import Test262NumericTextRules

/-! Stable conversions on the descriptor fragment. Coercing an array
requires a derivation for every element in increasing order. Omitted
or nullish elements still contribute to the separator count. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorScripts
open Objects Values

open Objects.Properties

inductive Joined (o : Object) : Nat → Nat → Text → Prop where
  | empty (i) : Joined o i 0 []
  | last {i a} (first : joinPart (o.own (Assign.indexKey i)) = some a) :
      Joined o i 1 a
  | next {i n a b} (first : joinPart (o.own (Assign.indexKey i)) = some a)
      (tail : Joined o (i+1) (n+1) b) : Joined o i (n+2) (a ++ 44 :: b)

variable {o : Object} {n i : Nat} {s : Text} {h : Store}

theorem Joined.result (h : Joined o i n s) : joinData o i n = some s := by
  induction h with
  | empty => rfl
  | last first =>
    rw [joinData,first]
    rfl
  | @next i n a b first _ ih =>
    rw [joinData,first]
    change (joinData o (i+1) (n+1)).bind (fun x => some (a ++ 44 :: x)) = some (a ++ 44 :: b)
    rw [ih]
    rfl

theorem joinData_iff : joinData o i n = some s ↔ Joined o i n s := by
  refine ⟨?_,Joined.result⟩
  induction n generalizing i s with
  | zero => intro eq; cases eq; exact .empty i
  | succ n ih =>
    intro eq
    rw [joinData] at eq
    cases v : joinPart (o.own (Assign.indexKey i)) with
    | none => rw [v] at eq; cases eq
    | some a =>
      rw [v] at eq
      cases n with
      | zero => cases eq; exact .last v
      | succ k =>
        change (joinData o (i+1) (k+1)).bind (fun x => some (a ++ 44 :: x)) = some s at eq
        cases w : joinData o (i+1) (k+1) with
        | none => rw [w] at eq; cases eq
        | some b =>
          rw [w] at eq
          cases eq
          exact .next v (ih w)

theorem Joined.unique {a b : Text} (x : Joined o i n a) (y : Joined o i n b) : a = b :=
  Option.some.inj (x.result.symm.trans y.result)

theorem no_getter_key {getter setter : Option ObjectId} {e c : Bool}
    (present : o.own (Assign.indexKey i) = some (.accessor getter setter e c)) :
    joinData o i (n+1) = none := by
  rw [joinData,present]
  rfl

theorem key_box {v : Datum} (saved : h.extra.boxed.lookup i = some v) :
    propertyKey h (.object i) = asKey (.primitive v) := by
  rw [propertyKey,convertObject,saved]
  rfl

theorem key_number {x : Number} :
    propertyKey h (.primitive (.number x)) = some (.string s) ↔
      NumberText.spelling x = s ∧ NumericText.toNumber s = some (NumberText.canonical x) ∧
      ordinaryName s = true := by
  change (do
    let k ← NumberText.render x
    guard (ordinaryName k)
    return Key.string k) = _ ↔ _
  constructor
  · intro ok
    cases text : NumberText.render x with
    | none => rw [text] at ok; cases ok
    | some k =>
      rw [text] at ok
      change (do guard (ordinaryName k); return Key.string k) = some (Key.string s) at ok
      cases allowed : ordinaryName k with
      | false => rw [allowed] at ok; cases ok
      | true =>
        rw [allowed] at ok
        cases ok
        exact ⟨(NumberText.render_iff.mp text).1,NumberText.roundtrip text,allowed⟩
  · rintro ⟨spelling,reads,allowed⟩
    rw [NumberText.render_iff.mpr ⟨spelling,reads⟩]
    change (do guard (ordinaryName s); return Key.string s) = some (Key.string s)
    rw [allowed]
    rfl

theorem same_number_key {a b : Number}
    (ka : propertyKey h (.primitive (.number a)) = some (.string s))
    (kb : propertyKey h (.primitive (.number b)) = some (.string s)) :
    NumberText.canonical a = NumberText.canonical b :=
  Option.some.inj ((key_number.mp ka).2.1.symm.trans (key_number.mp kb).2.1)

theorem numeric_text_length {d : Fields} {old : Nat} {w : Bool} {x : Number}
    (value : d.value = some (.primitive (.text s))) (reads : NumericText.Converts s x) :
    changeArrayLength h i o old w d =
      match Arrays.fromNumber o old w d x with
      | none => some ((rangeError h).map fun _ => false)
      | some result => some (changed h i result) := by
  rw [changeArrayLength,value]
  simp only [ArrayScripts.primitiveNumber, (NumericText.toNumber_iff _ _).mpr reads,
    Option.bind_eq_bind, Option.bind_some]
  cases Arrays.fromNumber o old w d x <;> rfl

theorem nonempty_properties (h : Store) (i : ObjectId) (u : Nat) (s : Text) :
    manyAt h i (.primitive (.text (u :: s))) = some (.typeError,h) := rfl

theorem empty_properties (h : Store) (i : ObjectId) :
    manyAt h i (.primitive (.text [])) = some (.normal (.object i),h) := rfl

end JsProof.Test262.DescriptorScripts
