import ObjectIntlLocaleTrapsGet
import ObjectForInExact
import ObjectIdentityCompare

/-!
Enumeration over the unmutated actualLookups Array visits precisely
the eight indices, never the hidden length. String(index) receives a
primitive string. Look up the corresponding element at every visit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleTraps
open Values (Text)
open Assign (indexKey lengthKey)
open Locales (text)
open Canonical.Effect (Log Memory)
set_option exponentiation.threshold 4096

def labels := (List.range 8).map fun n => (Nat.toDigits 10 n).map Char.toNat

def readIndex (name : Text) :=
  Objects.get Canonical.Effect.reject (traceHeap .has) 9 (.string name) (.object 9) 2

def sameIndex (name : Text) :=
  match readIndex name,Strings.toText api.strings (traceHeap .has) (text name) with
  | some (.normal x,_),some (.normal s,_) => Identity.same x (text s)
  | _,_ => false

theorem allIndices : labels.all sameIndex = true := by rfl

structure HasResults : Prop where
  order : output .has = labels.map text
  size : Get Canonical.Effect.reject (traceHeap .has) 9 lengthKey (.object 9) 2
    (.normal (ArrayCallback.indexValue 8),traceHeap .has)
  count : Get Canonical.Effect.reject (traceHeap .has) 3 lengthKey (.object 3) 2
    (.normal (ArrayCallback.indexValue 8),traceHeap .has)
  loop : ForIn.Walk ForIn.still (traceHeap .has) (ForIn.start 9) labels (traceHeap .has)
  complete : labels.Nodup ∧ ∀ k, k ∈ labels ↔
    ∃ n owner d, Search (traceHeap .has) 9 (.string k) n (some ⟨owner,d⟩) ∧ d.enumerable = true
  checks : ∀ k ∈ labels, sameIndex k = true

theorem hasResults : HasResults := by
  have loop : ForIn.run ForIn.still 16 (traceHeap .has) (ForIn.start 9) =
      some (labels,traceHeap .has) := by rfl
  exact ⟨rfl,get_iff.mpr rfl,get_iff.mpr rfl,ForIn.sound loop,
    (ForIn.enumeration loop).2,(Values.checked_all ..).mp allIndices⟩

end JsProof.Objects.Intl.LocaleTraps
