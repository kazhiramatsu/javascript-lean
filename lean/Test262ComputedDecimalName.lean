import Test262ComputedDecimalLex
import Test262NumberText
import Test262Computed

/-!
The same numeric spelling supplies the key in definition, indexing
and explicit String conversion. Numeric literals are rounded to the
binary64 grid. The chosen decimal text has to round-trip.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.DecimalKeys
open Values Objects

def Fixed.key (f : Fixed) : Option Text := do
  let n ← f.value
  let key ← NumberText.render n
  if WithComputed.safeKey key then some key else none

def Fixed.Rounded (f : Fixed) (n : Number) : Prop :=
  let r := Decimal.parts f.coefficient (-Int.ofNat f.places)
  Decimal.Rounded false r.1 r.2 n

def Fixed.Denotes (f : Fixed) (key : Text) : Prop :=
  ∃ n, f.Rounded n ∧ NumberText.spelling n = key ∧
    NumericText.toNumber key = some (NumberText.canonical n) ∧
    WithComputed.safeKey key = true

theorem Fixed.denotes {f : Fixed} {key} (ok : f.key = some key) : f.Denotes key := by
  rw [Fixed.key] at ok
  obtain ⟨n,read,ok⟩ := splitBind ok
  obtain ⟨units,formatted,ok⟩ := splitBind ok
  change (if WithComputed.safeKey units then some units else none) = some key at ok
  split at ok
  · rename_i safe
    cases ok
    have number := ((Decimal.ofParts_iff _ _ _ _).mp read).2.2
    have text := NumberText.render_iff.mp formatted
    exact ⟨n,number,text.1,text.2,safe⟩
  · cases ok

theorem Fixed.Denotes.unique {f : Fixed} {a b} (left : f.Denotes a) (right : f.Denotes b) :
    a = b := by
  obtain ⟨n,first,printed,_⟩ := left
  obtain ⟨m,second,other,_⟩ := right
  have same : n = m := Decimal.Rounded.unique first second
  cases same
  exact printed.symm.trans other

theorem Fixed.Denotes.keyOf {f : Fixed} {key} (ok : f.Denotes key) (explicit : Bool) :
    WithComputed.referenceKey (.text key) explicit = some (.string key) := by
  obtain ⟨_,_,_,_,safe⟩ := ok
  rw [WithComputed.explicit_string]
  change (if WithComputed.safeKey key then some (Key.string key) else none) = _
  rw [safe]
  rfl
end JsProof.Test262.Classes.DecimalKeys
