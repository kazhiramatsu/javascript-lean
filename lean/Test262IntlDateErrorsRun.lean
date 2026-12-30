import Test262IntlDateErrorsBound
import Test262IntlDateErrorsRead
import ObjectArrayDenseTrace

/-!
Project the unchanged source array into the general forEach rules.
Independently propagate the full post-exception state of every
bound call, with a common captured instance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateErrors
open Values Objects


open IntlRangeErrors (Setup)
open IntlRangeErrors.Scene (Clock Stable Store V)
open ArrayCallback.Dense (buffer executes request events)

def value (n : Number) := Objects.Value.primitive (.number n)
def callback : V → Bool
  | .primitive (.number n) => Binding.check n
  | _ => false

theorem callbacks (xs : List Number) (ok : xs.all Binding.check = true) :
    (xs.map value).all callback = true := by
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.map_cons,List.all_cons,Bool.and_eq_true]
    exact ⟨ok.1,ih ok.2⟩

def verify : Program → Bool
  | .parts xs => !xs.isEmpty && xs.all Trial.ok
  | .bound ns => !ns.isEmpty && decide (ns.length ≤ Arrays.maxLength) && ns.all Binding.check

structure Singular (xs : List Trial) : Prop where
  present : xs.isEmpty = false
  member : site.Listed
  selected : ∀ strict, IntlBrand.Resolved strict IntlBrand.r site
    (IntlBrand.initial site) (IntlBrand.ready site)
  prepared : standard.Prepared
  complete : ∀ clock, ∃ t, Sequence clock standard.start xs t ∧ Stable t

structure Bound (ns : List Number) : Prop where
  present : ns.isEmpty = false
  registered : "format" ∈ IntlAPI.getters "DateTimeFormat"
  prepared : Setup.date.Prepared
  visits : ∀ (call : Calls Unit) (h : Store) (i fn : ObjectId),
    h.node i = some (buffer (some 1) (ns.map value)) →
    ArrayCallback.Executes (ArrayCallback.Dense.ops call fn callback) h (request i fn)
      ⟨.normal .undef,h,events i fn 0 (ns.map value)⟩
  fresh : Binding.lift.node Binding.function = none
  complete : ∀ (clock : Clock) mode other,
    ∃ u, Binding.Walk clock mode other Binding.lift ns u ∧ Binding.Linked u

def Passed : Program → Prop
  | .parts xs => Singular xs
  | .bound ns => Bound ns

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  cases p with
  | parts xs =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact ⟨ok.1,IntlBrand.listed (by rfl),fun strict => IntlBrand.resolves strict (IntlBrand.live _),
      standard.prepared,fun clock => parts clock standard.prepared.stable ok.2⟩
  | bound ns =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    refine ⟨ok.1.1,.head _,Setup.date.prepared,?_,(Intl.Bound.remembered .date IntlConstruction.functionProto Binding.owner Binding.lift).1,
      fun clock mode other => Binding.run clock mode other ok.1.1 ok.2⟩
    intro call h i fn node
    exact executes call fn node (by rw [List.length_map];exact ok.1.2) (callbacks ns ok.2)
end JsProof.Test262.IntlDateErrors
