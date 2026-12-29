import Test262IteratorZipGateSample

/-!
Typeof, heritage, construction rejection and the result of every
individual argument combination. Empty-input successes still perform
GetIterator and consume the outer iterator in the positional branch.
No successful assertion may be justified by an unsupported callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (Memory Answer State data initial root routine symbol cursorNext helperProto)
open IteratorDraft (base ctor arrayProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)

def result (expect : Expected) : Answer → Bool
  | (.typeError,t) => match expect with
    | .typeError => !(data t).invalid
    | _ => false
  | (.normal (.object i),t) =>
    !(data t).invalid && match expect with
    | .normal => true
    | .typeError => false
    | .helper =>
      decide ((world t).instanceTest (.object i) ctor = some true) &&
      decide ((world t).parent i = some (.object helperProto)) &&
      decide (harness = some helperProto)
  | _ => false

def check (keyed : Bool) : Trial → Bool
  | .typeof s => decide (ascii ((world realm).typeof (.object (IteratorZip.method keyed).id)) = s)
  | .proto => decide ((world realm).parent (IteratorZip.method keyed).id = some (.object 1))
  | .construct =>
    let (_,h) := sample realm (.empty keyed)
    static h keyed &&
      decide (IteratorDraft.evaluateNew (.method (IteratorZip.method keyed).entry) = .typeError)
  | .invoke src opts expect => (invoke keyed src opts).any (result expect)

inductive Observed (keyed : Bool) : Trial → Prop where
  | kind (observed : ascii ((world realm).typeof (.object (IteratorZip.method keyed).id)) = s) :
      Observed keyed (.typeof s)
  | proto (observed : (world realm).parent (IteratorZip.method keyed).id = some (.object 1)) :
      Observed keyed .proto
  | denied (access : static (sample realm (.empty keyed)).2 keyed = true)
      (no : ¬ Constructors.Constructible (.method (IteratorZip.method keyed).entry)) :
      Observed keyed .construct
  | abrupt (run : invoke keyed src opts = some (.typeError,t)) (safe : (data t).invalid = false) :
      Observed keyed (.invoke src opts .typeError)
  | success (run : invoke keyed src opts = some (.normal (.object i),t))
      (safe : (data t).invalid = false) : Observed keyed (.invoke src opts .normal)
  | helper (run : invoke keyed src opts = some (.normal (.object i),t))
      (safe : (data t).invalid = false)
      (instanceOf : (world t).instanceTest (.object i) ctor = some true)
      (parent : (world t).parent i = some (.object helperProto))
      (intrinsic : harness = some helperProto) :
      Observed keyed (.invoke src opts .helper)

private theorem not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> first | rfl | cases h

theorem checked {keyed trial} (ok : check keyed trial = true) : Observed keyed trial := by
  cases trial with
  | typeof => exact .kind (of_decide_eq_true ok)
  | proto => exact .proto (of_decide_eq_true ok)
  | construct =>
    rw [check,Bool.and_eq_true] at ok
    exact .denied ok.1 ((IteratorDraft.denied_iff _).mp (of_decide_eq_true ok.2))
  | invoke src opts expect =>
    rw [check] at ok
    cases run : invoke keyed src opts with
    | none => rw [run] at ok;cases ok
    | some pair =>
      rw [run] at ok
      obtain ⟨e,t⟩ := pair
      change result expect (e,t) = true at ok
      cases e with
      | typeError =>
        cases expect <;> first | cases ok | exact .abrupt run (not_true ok)
      | throwValue => cases ok
      | normal v =>
        cases v with
        | primitive | symbol => cases ok
        | object i =>
          cases expect with
          | typeError =>
            change (!(data t).invalid && false) = true at ok
            rw [Bool.and_eq_true] at ok
            cases ok.2
          | normal =>
            change (!(data t).invalid && true) = true at ok
            rw [Bool.and_eq_true] at ok
            exact .success run (not_true ok.1)
          | helper =>
            change (!(data t).invalid &&
              (decide ((world t).instanceTest (.object i) ctor = some true) &&
               decide ((world t).parent i = some (.object helperProto)) &&
               decide (harness = some helperProto))) = true at ok
            rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
            exact .helper run (not_true ok.1) (of_decide_eq_true ok.2.1.1)
              (of_decide_eq_true ok.2.1.2) (of_decide_eq_true ok.2.2)

end JsProof.Test262.IteratorZipGate
