import Test262IntlNumeralParse

/-!
The table-based checks transfer to all agreeing catalogs. The
containment check needs no fixed glyphs, only the same locale and
numbering data for both services and one number slot in the pattern.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumeral
open Values Objects


open Intl.Numeral
open Intl.Options (ascii)

def accepts (service : Intl.Service) :=
  (Intl.Options.descriptors service).any (fun name => decide (name = "numberingSystem"))

def satisfies (r : ResultSlots) (t : Test) :=
  t.locale.all (fun v => decide (v = r.locale)) && decide (t.system = r.system)

def checked (t : Test) := satisfies (resolve standard t.request) t

def verify : Program → Bool
  | .resolutions s tests => accepts s && !tests.isEmpty && tests.all checked
  | .included xs n => !xs.isEmpty && decide (0 < n) && (Number.ofNat n).isFinite &&
      xs.all fun q => q.option.isNone

def Resolved (t : Test) :=
  ∀ d, Data d t.request →
    let r := resolve d t.request
    (∀ x, t.locale = some x → x = r.locale) ∧ t.system = r.system ∧
      ∀ h, Readback h r

theorem correct {t : Test} (ok : checked t = true) : Resolved t := by
  intro d data
  dsimp only
  rw [agrees data]
  rw [checked,satisfies,Bool.and_eq_true] at ok
  refine ⟨?_,of_decide_eq_true ok.2,fun h => readback h _⟩
  intro x h
  have good := ok.1
  rw [h] at good
  exact of_decide_eq_true good

def Included (q : Request) (n : Nat) :=
  q.option = none ∧ ∀ d (format : Partition) a z,
    List.IsInfix (body (format (resolve d q) n))
      (relative (ascii "second") a z (format (resolve d (hidden d q.base q.extension)) n))

def Passed : Program → Prop
  | .resolutions s tests =>
    accepts s = true ∧ tests.isEmpty = false ∧ ∀ t ∈ tests, Resolved t
  | .included xs n =>
    xs.isEmpty = false ∧ 0 < n ∧ (Number.ofNat n).isFinite = true ∧
    Intl.Relative.singular (ascii "seconds") = some (ascii "second") ∧
    ∀ q ∈ xs, Included q n

theorem verified {p : Program} (yes : verify p = true) : Passed p := by
  cases p with
  | resolutions s tests =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at yes
    exact ⟨yes.1.1,yes.1.2,fun _ hit => correct ((checked_all ..).mp yes.2 _ hit)⟩
  | included xs n =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at yes
    refine ⟨yes.1.1.1,of_decide_eq_true yes.1.1.2,yes.1.2,rfl,?_⟩
    intro q hit
    have plain := (checked_all ..).mp yes.2 q hit
    obtain ⟨b,e,opt⟩ := q
    cases opt with
    | none => exact ⟨rfl,fun d f a z => includes d b e f n _ a z⟩
    | some _ => cases plain

end JsProof.Test262.IntlNumeral
