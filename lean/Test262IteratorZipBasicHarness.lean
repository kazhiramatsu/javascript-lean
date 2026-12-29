import Test262IteratorZipBasicObserve

/-!
Enumerate the pinned helper's nested for-of loops over all prefixes.
The constants are ASCII, so slice and split on the empty string are
take and singleton UTF-16 text construction, respectively.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipBasic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open Iteration.Zip (Mode atColumn)
open Iteration.Zip.Dense (Column Verdict)
def prefixes (letters : Text) : List (List V) :=
  (List.range (letters.length + 1)).map fun n =>
    (letters.take n).map (fun c => .primitive (.text [c]))

def combinations : List Inputs :=
  let a := prefixes (ascii "abcd")
  let b := prefixes (ascii "efgh")
  let c := prefixes (ascii "ijkl")
  [[]] ++ a.map (fun x => [x]) ++
    a.flatMap (fun x => b.map (fun y => [x,y])) ++
    a.flatMap fun x => b.flatMap fun y => c.map fun z => [x,y,z]

def stringValue : V → Bool
  | .primitive (.text _) => true
  | _ => false

def safe (xs : Inputs) :=
  decide (xs.length ≤ 3) &&
    xs.all (fun vs => decide (vs.length ≤ Arrays.maxLength) && vs.all stringValue)

theorem safe_inputs {xs} (ok : safe xs = true) : Eligible xs := by
  rw [safe,Bool.and_eq_true,Values.checked_all] at ok
  refine ⟨of_decide_eq_true ok.1,?_⟩
  intro vs h
  have good := ok.2 vs h
  rw [Bool.and_eq_true,Values.checked_all] at good
  refine ⟨of_decide_eq_true good.1,?_⟩
  intro v mem
  have hit := good.2 v mem
  unfold stringValue at hit
  split at hit
  · apply text_ok
  · contradiction

theorem count : combinations.length = 156 := by kernel_rfl
theorem all_safe : combinations.all safe = true := by kernel_rfl
theorem helper_input {xs} (used : xs ∈ combinations) : Eligible xs :=
  safe_inputs ((Values.checked_all _ _).mp all_safe _ used)

end JsProof.Test262.IteratorZipBasic
