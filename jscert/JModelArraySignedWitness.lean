import JModelArraySignedTrial

/-!
Extract the exact sign, NaN or object identity established by the
source comparison. In particular strict equality with zero by itself
does not identify the value that a later length read would observe.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.SignedLengthVM
open Objects Test262 Values
open Test262.ArrayCoercion (Memory initial src inert)
open Test262.ArraySigned (Method proto function Trial Observed)
open GeneratorMeta (V num)
open Flow.Linear (machine)
open Flow (Runs)
open ArrayLengthVM (Run run_iff)
open Conversion (valueOfKey)
open Assign (lengthKey)
variable {h t : Memory} {v w : V} {x : Trial} {m : Method} {b : Bool} {n : Number}

def infinity (negative : Bool) := if negative then Number.negInfinity else Number.posInfinity
def zero (negative : Bool) := if negative then Number.negZero else Number.posZero

theorem sign (seen : Observed v w (.strict .posZero (some (infinity b)))) :
    w = .primitive (.number (zero b)) := by
  cases seen with
  | @strict x _ _ eq recip =>
    have matchRatio := ratio_iff.mpr recip
    rcases (Number.strictEqual_iff x _).mp eq with ⟨_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ <;>
      cases b <;> first | rfl | cases matchRatio

theorem sign_iff : Runs machine (expect v w (.strict .posZero (some (infinity b)))) h () t ↔
    w = .primitive (.number (zero b)) ∧ h = t := by
  rw [expect_iff]
  refine ⟨fun ⟨ok,last⟩ => ⟨sign ok,last⟩,?_⟩
  rintro ⟨rfl,last⟩
  cases b <;> exact ⟨check_iff.mp rfl,last⟩

theorem same_iff : Runs machine (expect v w (.same n)) h () t ↔
    w = .primitive (.number n) ∧ h = t := by
  rw [expect_iff]
  constructor
  · rintro ⟨seen,last⟩
    cases seen with
    | same proof => exact ⟨congrArg Objects.Value.primitive ((Harness.same_iff _ _).mp proof),last⟩
  · rintro ⟨rfl,last⟩
    exact ⟨.same ((Harness.same_iff _ _).mpr rfl),last⟩

theorem inherited (ran : Runs machine (supply (.boxed b)) h v t)
    (found : h.node proto = some parent) :
    ∃ i, v = .object i ∧ h.node i = none ∧ t.node i = some (Boxing.blank proto) ∧
      Search t i valueOfKey 2 (some ⟨proto,.data (.object function) true false true⟩) ∧
      Run (ArrayConversionVM.invoke (.object function) (.object i) []) t
        (.normal (num 0),ArrayCoercion.mark t .number) := by
  cases (supply_iff.mp ran) with
  | object wrap =>
    cases wrap with
    | make converted load fresh free stored extra kept =>
      obtain ⟨lookup,go⟩ := ArraySigned.inherited (.make converted load fresh free stored extra kept)
        ⟨parent,found,rfl⟩
      refine ⟨_,rfl,free,stored,lookup,run_iff.mpr ?_⟩
      rw [ArrayConversionVM.invoked]
      exact go

theorem parent_present (ok : Runs machine (begin m) initial () h) :
    h.node proto = some parent := by
  obtain ⟨u,start,rfl⟩ := begin_iff.mp ok
  cases start with
  | borrowed _ write =>
    obtain ⟨_,_,applied⟩ := write
    generalize Option.map Found.descriptor _ = kind at applied
    cases applied with
    | absent data | data data => cases data <;> rfl

theorem exact_read (ran : Runs machine (trial x) h () t)
    (check : x.check = .strict .posZero (some (infinity b))) :
    Iteration.Indexed.read t src lengthKey = some (.primitive (.number (zero b))) := by
  obtain ⟨_,_,_,_,_,input,_,_,_,get,seen,_⟩ := phases.mp ran
  rw [check] at seen
  rw [← sign seen]
  exact (readable (meaningful (supply_iff.mp input) seen)).mp get

theorem same_reference (ran : Runs machine (trial x) h () t)
    (boxed : x.length = .boxed b) (check : x.check = .alias) :
    ∃ i, h.node i = none ∧ Iteration.Indexed.read t src lengthKey = some (.object i) := by
  obtain ⟨v,_,_,_,_,input,_,_,_,get,seen,_⟩ := phases.mp ran
  rw [check] at seen
  rw [boxed] at input
  cases seen
  cases supply_iff.mp input with
  | object wrap =>
    cases wrap with
    | make _ _ _ free => exact ⟨_,free,(readable (by intro eq; cases eq)).mp get⟩

end JsProof.JSCert.Registered.SignedLengthVM
