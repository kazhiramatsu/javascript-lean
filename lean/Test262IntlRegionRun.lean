import Test262IntlRegionParse

/-!
Lift the abstract ECMAScript Internationalization queries to
the ordered search, adjacent checks, and language-contrast suites.
The only data premises concern reference values and table coverage.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRegion
open Values Objects


open Intl.Region

def canadian (x : Compare) := decide (x.region = languages.region ∧
  x.first = languages.first ∧ x.second = languages.second)

theorem first {x : Compare} (h : canadian x = true) : x = languages := by
  obtain ⟨r,f,s⟩ := of_decide_eq_true h
  cases x
  exact congrArg (fun t => Compare.mk t _ _) r |>.trans
    ((congrArg (fun t => Compare.mk _ t _) f).trans (congrArg (fun t => Compare.mk _ _ t) s))

def verify : Program → Bool
  | .find _ _ [] | .levels _ [] | .contrasts [] => false
  | .find s _ (c::cs) => c.subject.valid && (c::cs).all (Candidate.route s)
  | .levels s (p::ps) => (p::ps).all (Pair.verified s)
  | .contrasts (c::_) => canadian c

def Passed : Program → Prop
  | .find s _ cs => ∀ d, Usable d s cs →
      ∃ c, Looked d s cs (some c) ∧ c ∈ cs ∧
        d.query s c.baseline ≠ d.read s c.reference ∧ Equal d s c.toPair
  | .levels s ps => ∀ d, Prepared d s ps →
      Distinguished d s ps ∧ ∀ p ∈ ps, Equal d s p
  | .contrasts cs => ∀ d, TimeData d →
      languages.differs d = true ∧ Intl.Region.run d cs = some languages

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  cases p with
  | find s k cs =>
    cases cs with
    | nil => cases ok
    | cons c cs =>
      rw [verify,Bool.and_eq_true] at ok
      exact fun _ data => selected ok.2 data
  | levels s ps =>
    cases ps with
    | nil => cases ok
    | cons p ps => exact fun _ data => ordered ok data
  | contrasts cs =>
    cases cs with
    | nil => cases ok
    | cons c cs => rw [first ok]; exact fun _ data => found data cs

end JsProof.Test262.IntlRegion
