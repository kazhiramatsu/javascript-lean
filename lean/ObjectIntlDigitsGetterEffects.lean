import ObjectIntlDigitsGetters

/-!
Apply both descriptor additions and expose the getter outcomes.
Duplicate reads and reversed significant getter order trigger the
assertion object. Fraction logs are ordinary indexed array writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Digits.Getters
open Values (Text)
open Options (ascii field)
open Locales (text)
open Assign (indexKey lengthKey)

def repeated (m : Mode) (i : Nat) (h : Store) :=
  call m i (.object 1) [] h = (.throwValue (.object 4),h)

def highOnly : Store := {(initial .significant) with extra:={last:=true}}
def lowOnly : Store := {(initial .significant) with extra:={first:=true}}

structure Significant : Prop where
  first : Properties.Applied zero (field Mode.significant.low) {getter:=some (some 2)}
    (low .significant)
  last : Properties.Applied (low .significant) (field Mode.significant.high)
    {getter:=some (some 3)} (bag .significant)
  before : (initial .significant).extra.first = false ∧ (initial .significant).extra.last = false
  read : Completed .significant
  seen : (final .significant).extra.first = true ∧ (final .significant).extra.last = true
  reversed : call .significant 3 (.object 1) [] (initial .significant) = (.normal one,highOnly) ∧
    repeated .significant 2 highOnly
  duplicate : call .significant 2 (.object 1) [] (initial .significant) = (.normal one,lowOnly) ∧
    repeated .significant 2 lowOnly ∧ repeated .significant 3 (final .significant)

theorem significant : Significant :=
  ⟨Properties.define_iff.mp rfl,Properties.define_iff.mp rfl,
    ⟨rfl,rfl⟩,completed _,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

def added (xs : List Text) (k : Text) :=
  Arrays.Element (row xs) xs.length true (indexKey xs.length)
    (.full (.fresh (text k))) (row (xs ++ [k]))

def sees (k : Key) (v : Value) := ∀ c, Get c (final .fraction) 5 k (.object 5) 1
  (.normal v,final .fraction)

structure Fractions : Prop where
  read : Completed .fraction
  first : added [] (ascii Mode.fraction.low)
  last : added [ascii Mode.fraction.low] (ascii Mode.fraction.high)
  length : sees lengthKey (ArrayCallback.indexValue 2)
  minimum : sees (indexKey 0) (text (ascii Mode.fraction.low))
  maximum : sees (indexKey 1) (text (ascii Mode.fraction.high))

theorem fractions : Fractions :=
  ⟨completed _,Arrays.element_iff.mp rfl,Arrays.element_iff.mp rfl,
    fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩

end JsProof.Objects.Intl.Digits.Getters
