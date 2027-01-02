import JModelArraySignedWrapper

/-!
A normal read of a missing getter would give undefined. The supplied
length is always a Number or an object. Each admitted comparison
independently excludes that fallback, including the identity branch.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SignedLengthVM
open Objects Values Test262
open Test262.ArrayCoercion (Memory src inert)
open Test262.ArraySigned (Observed Check Supplied Input Reciprocal)
open GeneratorMeta (V)
open Test262.Compound.ArithmeticNumber (quotient)
open Flow.Linear (Code machine effect require require_iff fetch)
open Flow (Runs)
open Assign (lengthKey)
variable {h t u : Memory} {v w : V} {x : Input} {c : Check}
  {n : Number} {q : Option Number}

def divide (n : Number) : Option Number → Code Memory Unit
  | none => .done ()
  | some r => fetch (quotient (.ofNat 1) n) fun d =>
      require (d.strictEqual r = true) (.done ())

theorem divide_iff : Runs machine (divide n q) h () t ↔ Reciprocal n q ∧ h = t := by
  cases q with
  | none => exact ⟨fun done => ⟨True.intro,(Flow.Runs.done_iff.mp done).2⟩,
      fun ⟨_,eq⟩ => eq ▸ .done⟩
  | some r =>
    rw [divide,Flow.Linear.runs_iff,Flow.Linear.lookup]
    constructor
    · intro ran
      obtain ⟨d,value,step⟩ := Assign.bind_some_iff.mp ran
      obtain ⟨matched,last⟩ := require_iff.mp (Flow.Linear.runs_iff.mpr step)
      exact ⟨⟨d,value,matched⟩,(Flow.Runs.done_iff.mp last).2⟩
    · rintro ⟨⟨d,value,matched⟩,rfl⟩
      rw [value]
      exact Flow.Linear.runs_iff.mp (require_iff.mpr ⟨matched,.done⟩)

theorem ratio_iff : ArraySigned.ratio n q = true ↔ Reciprocal n q := by
  refine ⟨ArraySigned.divided,?_⟩
  cases q with
  | none => exact fun _ => rfl
  | some =>
    rintro ⟨d,value,matched⟩
    rw [ArraySigned.ratio,value]
    exact matched

def expect (v w : V) : Check → Code Memory Unit
  | .alias => require (v = w) (.done ())
  | .same expected => match w with
    | .primitive d => require (Harness.same d (.number expected) = true) (.done ())
    | _ => .blocked "expected a primitive length"
  | .strict expected reciprocal => match w with
    | .primitive (.number actual) =>
      require (actual.strictEqual expected = true) (divide actual reciprocal)
    | _ => .blocked "expected a Number length"

theorem expect_iff : Runs machine (expect v w c) h () t ↔ Observed v w c ∧ h = t := by
  constructor
  · intro ok
    cases c with
    | alias =>
      obtain ⟨rfl,last⟩ := require_iff.mp ok
      exact ⟨.alias,(Flow.Runs.done_iff.mp last).2⟩
    | same =>
      cases w with
      | primitive =>
        obtain ⟨same,last⟩ := require_iff.mp ok
        exact ⟨.same same,(Flow.Runs.done_iff.mp last).2⟩
      | _ => cases ok
    | strict =>
      cases w with
      | primitive d =>
        cases d with
        | number =>
          obtain ⟨strict,next⟩ := require_iff.mp ok
          obtain ⟨ratio,last⟩ := divide_iff.mp next
          exact ⟨.strict strict ratio,last⟩
        | _ => cases ok
      | _ => cases ok
  · rintro ⟨seen,rfl⟩
    cases seen with
    | alias => exact require_iff.mpr ⟨rfl,.done⟩
    | same same => exact require_iff.mpr ⟨same,.done⟩
    | strict strict ratio => exact require_iff.mpr ⟨strict,divide_iff.mpr ⟨ratio,rfl⟩⟩

theorem check_iff : ArraySigned.check v w c = true ↔ Observed v w c := by
  refine ⟨ArraySigned.observed,?_⟩
  intro seen
  cases seen with
  | alias => exact decide_eq_true (Eq.refl v)
  | same same => exact same
  | strict strict ratio => rw [ArraySigned.check,strict,ratio_iff.mpr ratio]; rfl

theorem meaningful (given : Supplied h x v u) (seen : Observed v w c) : w ≠ .undef := by
  intro empty
  cases seen with
  | alias =>
    cases given with
    | primitive => cases empty
    | object boxed => cases boxed; cases empty
  | same same => cases empty; cases same
  | strict => cases empty

theorem readable (seen : w ≠ .undef) :
    Get inert h src lengthKey (.object src) h.nodes.length (.normal w,h) ↔
      Iteration.Indexed.read h src lengthKey = some w := by
  refine ⟨?_,fun hit => Iteration.Indexed.get_data hit inert⟩
  rintro ⟨hit,path,got⟩
  rw [Iteration.Indexed.read,search_iff.mp path]
  cases hit with
  | none => cases got; rfl
  | some found =>
    obtain ⟨_,d⟩ := found
    cases d with
    | data => cases got; rfl
    | accessor f =>
      cases f with
      | none => cases got; exact False.elim (seen rfl)
      | some => cases got

end JsProof.JSCert.Registered.SignedLengthVM
