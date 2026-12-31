import ObjectIntlNumberSpanRestore

/-!
Retain rounding evidence for both endpoints and compare the two
ordinary displays before considering collapse. In particular an exact
tie and a tie after rounding take the same approximately branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberSpan
open Values (Text)
open Sign (Parts)
open Round (Decimal Raw)

def digits (l : Site) (r : Raw) :=
  GroupDigits.numeral l.mode 3 l.group l.point (r.layout 1 false)

def numeral (l : Site) (p : Plan) (x : Decimal) : Option Parts := do
  guard (x.negative = false)
  let r ← Round.run .halfExpand x p.slots
  guard (r.layout 1 false).wellFormed
  return digits l r

structure Endpoint (l : Site) (p : Plan) (x : Decimal) (ps : Parts) : Prop where
  sign : x.negative = false
  result : ∃ r, Round.Rounded .halfExpand x p.slots r ∧
    (r.layout 1 false).WellFormed ∧
    (GroupDigits.groups l.mode 3 (r.layout 1 false).whole).flatten = (r.layout 1 false).whole ∧
    ps = digits l r

theorem finish {l p x ps} (ok : numeral l p x = some ps) : Endpoint l p x ps := by
  obtain ⟨_,positive,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨r,run,next⟩ := Assign.bind_some_iff.mp next
  obtain ⟨_,valid,last⟩ := Assign.bind_some_iff.mp next
  cases last
  refine ⟨?_,⟨r,Round.rounded run,Round.Body.sound ?_,GroupDigits.digitOrder (by decide) _ _,rfl⟩⟩
  · unfold guard at positive
    split at positive
    · assumption
    · cases positive
  · unfold guard at valid
    split at valid
    · assumption
    · cases valid

def partition (l : Site) (p : Plan) (x y : Decimal) : Option (List Item) := do
  let a ← numeral l p x
  let b ← numeral l p y
  guard (separated l p a b)
  let ps := output true l p a b
  guard (decide (ps.length ≤ Arrays.maxLength) && Strings.allowed (render ps))
  return ps

structure Prepared (l : Site) (p : Plan) (x y : Decimal) (ps : List Item) : Prop where
  setup : Setup l p
  parts : ∃ a b, Endpoint l p x a ∧ Endpoint l p y b ∧
    ps = output true l p a b ∧
    (same l p a b = true → ∀ i ∈ ps, i.origin = .shared) ∧
    (∀ c d, separated l p c d = true →
      render ps = render (output true l p c d) →
      render (output false l p a b) = render (output false l p c d))
  count : ps.length ≤ Arrays.maxLength
  fits : Text.Representable (render ps)

theorem ready {l p x y ps} (ok : partition l p x y = some ps) : Prepared l p x y ps := by
  obtain ⟨a,left,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,right,next⟩ := Assign.bind_some_iff.mp next
  obtain ⟨_,accepted,next⟩ := Assign.bind_some_iff.mp next
  obtain ⟨_,allowed,last⟩ := Assign.bind_some_iff.mp next
  cases last
  unfold guard at accepted allowed
  split at accepted
  next good =>
    split at allowed
    next ok =>
      rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨setup l p,⟨a,b,finish left,finish right,rfl,shared,
        fun _ _ => unambiguous good⟩,ok.1,Strings.allowed_iff.mp ok.2⟩
    next => cases allowed
  next => cases accepted

end JsProof.Objects.Intl.NumberSpan
