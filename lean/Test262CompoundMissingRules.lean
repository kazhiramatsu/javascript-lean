import Test262CompoundMissingRun

/-!
Characterize every ReferenceError and distinguish it from benign
short-circuit evaluation. A left fault arises at GetValue. A right
fault occurs only after a successful left read and a positive demand.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundMissing
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator)
open CompoundEnv (context initial unsupported referenceError referenceMatch)
open Objects.Compound.Env (Record)

variable {h : World} {strict : Bool} {x y : String} {op : Operator}
  {old arg : V} {f : Fault}

def thrown (h : World) : Outcome State V :=
  (.throwValue (referenceError h).1,(referenceError h).2)

theorem unbound_exact :
    unbound strict x h none = some (thrown h) := rfl

theorem lhs_exact : (Fault.lhs x op arg).run strict = some (thrown initial) := by
  apply Objects.Compound.no_rhs_after_throw
    (left := none) (t := initial) (u := (referenceError initial).2) <;> rfl

theorem rhs_skipped (skip : op.skip old = true) :
    (Fault.rhs x old op y).run strict = some (.normal old,put initial "outer" old) := by
  exact Objects.Compound.short_circuit (left := some (.frame 0)) (r := .frame 0)
    (t := put initial "outer" old) rfl rfl skip

theorem rhs_demanded (yes : op.skip old = false) :
    (Fault.rhs x old op y).run strict = some (thrown (put initial "outer" old)) := by
  exact Objects.Compound.abrupt_rhs (left := some (.frame 0)) (r := .frame 0)
    (t := put initial "outer" old) (u := put initial "outer" old) rfl rfl yes rfl

theorem exact_iff : f.run strict = some (thrown f.start) ↔ f.Demanded := by
  cases f with
  | lhs => exact ⟨fun _ => True.intro,fun _ => lhs_exact⟩
  | rhs x old op y =>
    cases skip : op.skip old with
    | false => exact ⟨fun _ => skip,fun _ => rhs_demanded skip⟩
    | true =>
      constructor
      · intro hit; rw [rhs_skipped skip] at hit; cases hit
      · intro no; change op.skip old = false at no; rw [skip] at no; cases no

theorem caught_iff {test : Test} : test.check strict = true ↔
    test.fault.valid = true ∧ test.fault.Demanded ∧
      observe (referenceError test.fault.start).2 (referenceError test.fault.start).1 test.assertion = true := by
  rw [Test.check,Bool.and_eq_true]
  constructor
  · rintro ⟨valid,ok⟩
    have need : test.fault.Demanded := by
      cases hit : test.fault with
      | lhs => exact True.intro
      | rhs x old op y =>
        cases skip : op.skip old with
        | false => exact skip
        | true => rw [hit,rhs_skipped skip] at ok; cases ok
    rw [exact_iff.mpr need] at ok
    exact ⟨valid,need,ok⟩
  · rintro ⟨valid,need,ok⟩
    rw [exact_iff.mpr need]
    exact ⟨valid,ok⟩

theorem preserved {test : Test} {expected : V}
    (form : test.assertion = .constructor (some expected))
    (ok : test.check strict = true) :
    CompoundEnv.load (referenceError test.fault.start).2 0 = some expected := by
  obtain ⟨_,_,observed⟩ := caught_iff.mp ok
  rw [form,observe,Bool.and_eq_true] at observed
  exact of_decide_eq_true observed.2
end JsProof.Test262.CompoundMissing
