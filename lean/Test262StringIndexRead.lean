import Test262Reflexivity
import Test262StringCaseFields

/-! Indexed access to a primitive string with a nonnegative safe
integer key. A missing own property requires the prototype lookup.
The receiver remains the primitive, and the string key comes from
the checked Number-to-string operation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringIndexRead
open Objects
open Values (Datum Text Number)
open StringScripts (World getter)
open StringCalls (origin)

def read (h : World) (s : Text) (i : Nat) : Option (Datum × World) := do
  if i ≤ 9007199254740991 then
    match Text.atUnit s i with
    | some units => return (.text units,h)
    | none =>
      let name ← NumberText.render (.ofNat i)
      let (.normal (.primitive d),t) ← Objects.get getter h origin (.string name)
        (.primitive (.text s)) 3 | none
      return (d,t)
  else none

inductive Read (h : World) (s : Text) (i : Nat) : Datum → World → Prop where
  | own : i ≤ 9007199254740991 → i < s.length →
      (Datum.text s).read (.unit false i) = (Datum.text [u]).out →
      Read h s i (.text [u]) h
  | prototype : i ≤ 9007199254740991 → s.length ≤ i →
      (Datum.text s).read (.unit false i) = .prototype (.index i) →
      NumberText.spelling (.ofNat i) = name →
      NumericText.toNumber name = some (NumberText.canonical (.ofNat i)) →
      Get getter h origin (.string name) (.primitive (.text s)) 3 (.normal (.primitive d),t) →
      Read h s i d t

variable {s : Text} {i : Nat} {h t : World} {d : Datum}

theorem read_own (safe : i ≤ 9007199254740991) (inside : i < s.length) :
    read h s i = some (.text [s[i]],h) := by
  rw [read,ite_eq_left safe,Text.atUnit_get inside]
  rfl

theorem read_prototype (safe : i ≤ 9007199254740991) (outside : s.length ≤ i)
    (hit : read h s i = some (d,t)) : Read h s i d t := by
  rw [read,ite_eq_left safe,Text.atUnit_none.mpr outside] at hit
  obtain ⟨name,printed,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨out,lookup,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next =>
    cases done
    obtain ⟨spelling,parsed⟩ := NumberText.render_iff.mp printed
    exact .prototype safe outside (by rw [Datum.read,Text.atUnit_none.mpr outside])
      spelling parsed (get_iff.mpr lookup)
  next => cases done

theorem verified (ok : read h s i = some (d,t)) : Read h s i d t := by
  by_cases safe : i ≤ 9007199254740991
  · cases Nat.lt_or_ge i s.length with
    | inl hit =>
      rw [read_own safe hit] at ok
      cases ok
      exact .own safe hit (StringUnitLoop.indexed hit)
    | inr outside => exact read_prototype safe outside ok
  · rw [read,ite_eq_right safe] at ok
    cases ok

theorem empty_missing (i : Nat) :
    (Datum.text []).read (.unit false i) = .prototype (.index i) := by
  rw [Datum.read,Text.atUnit_none.mpr (Nat.zero_le i)]

theorem pristine_empty :
    Read StringCaseLegacy.initial [] 0 .undef StringCaseLegacy.initial :=
  verified (by kernel_rfl)

def withZero (h : World) :=
  h.setNode 0 {properties := [(.string [48],.fresh (.primitive (.flag true)))]}

theorem inherited_on_empty :
    Read (withZero StringCaseLegacy.initial) [] 0 (.flag true) (withZero StringCaseLegacy.initial) :=
  verified (by kernel_rfl)

theorem masked_on_nonempty (u : Nat) (tail : Text) :
    read (withZero h) (u :: tail) 0 = some (.text [u],withZero h) :=
  read_own (by decide) (Nat.zero_lt_succ _)

end JsProof.Test262.StringIndexRead
