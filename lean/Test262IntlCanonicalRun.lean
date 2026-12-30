import Test262IntlCanonicalData
import Test262IntlCanonicalRead
import ObjectIntlRows

/-!
The private-use loop uses the ordinary forEach visit theorem over
its actual string elements. Matching array values are provided by the
fresh-array proof and the independent expected array literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonical
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Options (every Each each)
open Intl.Locales (text)
open Intl.Canonical (Tags)

def expectedArray (xs : Tags) := Arrays.literal (some 1) ((xs.map text).map some)
def comparable (xs : Tags) := expectedArray xs = some (Intl.Canonical.output 1 xs)

theorem expected {src xs} (ok : valid src xs = true) : comparable xs := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  have bound : ((xs.map text).map some).length ≤ Arrays.maxLength := by
    rw [List.length_map,List.length_map]; exact ok.1.2
  rw [comparable,expectedArray,Arrays.literal,ite_eq_left bound,List.length_map]
  rfl

def perEntry : V → Bool
  | .primitive (.text tag) => valid (.tag tag) [tag]
  | _ => false

def Correct (v : V) := ∃ t, v = text t ∧ PassedRow (.tag t) [t] ∧ comparable [t]

theorem correct : ∀ v, perEntry v = true → Correct v := by
  intro v ok
  rw [perEntry.eq_def] at ok
  split at ok
  · exact ⟨_,rfl,passed ok,expected ok⟩
  · cases ok

def check : Program → Bool
  | .order xs a b => valid (.array xs) [a,b]
  | .direct rows => !rows.isEmpty && rows.all (fun r => valid r.input r.expected)
  | .loop xs => every (xs.map text) perEntry

def Observed : Program → Prop
  | .order xs a b => PassedRow (.array xs) [a,b]
  | .direct rows => rows.isEmpty = false ∧
      ∀ r ∈ rows, PassedRow r.input r.expected ∧ comparable r.expected
  | .loop xs => Each (xs.map text) perEntry Correct

def Program.helper : Program → Bool
  | .order .. => false
  | _ => true

def verify (helpers : Bool) (p : Program) := decide (p.helper = helpers) && check p

structure Passed (helpers : Bool) (p : Program) : Prop where
  helper : p.helper = helpers
  static : IntlLanguageTags.Static
  observed : Observed p

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,IntlLanguageTags.available,?_⟩
  have test := ok.2
  cases p with
  | order => exact passed test
  | direct rows =>
    rw [check,Bool.and_eq_true,Bool.not_eq_true'] at test
    have all := (Values.checked_all _ _).mp test.2
    exact And.intro test.1 (fun r mem => ⟨passed (all r mem),expected (all r mem)⟩)
  | loop => exact each test correct

end JsProof.Test262.IntlCanonical
