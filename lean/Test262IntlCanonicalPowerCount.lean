import Test262IntlCanonicalPowerProof
import Test262IntlLanguageTagsLoop
import NumberOrder

/-!
For the final literal getter the old value is compared and the
increment survives normal and throwing calls. Only the first call
is reached. The second read is a separate counterfactual control.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalPower
open Values Objects


open Intl.Canonical (Traversed normal)
open Intl.Canonical.Effect (Log Memory log realm ordinary inert ops)
open Assign (lengthKey)
open ArrayCallback (indexValue)
open IntlLanguageTags (increment increases)
namespace Count

def getter : Descriptor := .accessor (some 6) none true true
def start := realm (ordinary.put lengthKey getter) ordinary
def occurrences : Log → Nat
  | [] => 0
  | .call 6 _ _::es => occurrences es + 1
  | _::es => occurrences es
def count (h : Memory) := Number.ofNat (occurrences h.extra)

def invoke : Calls Log := fun id self args h =>
  if id = 6 ∧ self = .object 3 ∧ args = [] then
    let t := log h (.call id self args)
    if (count h).gt (.ofNat 0) then (.throwValue (indexValue 42),t)
    else (.normal (indexValue 0),t)
  else (.typeError,h)

def api := ops invoke inert
def step (h : Memory) := log (log h .length) (.call 6 (.object 3) [])
def first := step start
def later := step first

structure Observed : Prop where
  declared : count start = .ofNat 0
  compared : (count start).gt (.ofNat 0) = false
  assigned : increment (count start) = some (count first)
  read : Get invoke (log start .length) 3 lengthKey (.object 3) 2 (.normal (indexValue 0),first)
  returned : Done api start first []
  countOnce : count (normal 1 first []).2 = .ofNat 1
  order : (normal 1 first []).2.extra = [.length,.call 6 (.object 3) []]
  length : ∀ call, Get call (normal 1 first []).2 9 lengthKey (.object 9) 1
    (.normal (indexValue 0),(normal 1 first []).2)
  contrast : (count first).gt (.ofNat 0) = true ∧
    increment (count first) = some (count later) ∧
    api.indexed.get first 3 lengthKey = some (.throwValue (indexValue 42),later)

theorem observed : Observed := by
  have getter : Get invoke (log start .length) 3 lengthKey (.object 3) 2
      (.normal (indexValue 0),first) := get_iff.mpr rfl
  have got : Strings.Coerced api.strings first (indexValue 0) .number
      api.strings.codec.asNumber (.normal (.ofNat 0),first) := Strings.coerce_iff.mp rfl
  have path : Traversed api 3 start (.normal [],first) := by
    refine .normal (get_iff.mp getter) (.normal got ?_)
    rw [ArraySearch.length_nat (n:=0) (by decide)]
    rfl
  have out := done (ops:=api) rfl path (by decide)
  exact ⟨rfl,by kernel_rfl,increases (i:=0) (by decide),getter,out,rfl,rfl,
    out.allocated.length,by kernel_rfl,increases (i:=1) (by decide),by kernel_rfl⟩
end Count
end JsProof.Test262.IntlCanonicalPower
