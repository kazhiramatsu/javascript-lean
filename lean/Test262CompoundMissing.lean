import Test262CompoundMissingRules

/-!
The checked script carries the parsed assignment, proof of its
abrupt completion, and the correct kind of error observation. Fresh
names and demand of the unbound reference are mandatory.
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

def Passed (strict : Bool) (p : Program) : Prop :=
  ∃ test, p.materialize = some test ∧ test.fault.valid = true ∧ test.fault.Demanded ∧
    Objects.Compound.Executes (test.fault.actions strict) test.fault.op test.fault.start
      (thrown test.fault.start) ∧
    observe (referenceError test.fault.start).2 (referenceError test.fault.start).1 test.assertion = true

theorem check_iff {strict : Bool} {p : Program} : p.check strict = true ↔ Passed strict p := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.materialize with
    | none => rw [hit] at ok; cases ok
    | some test =>
      rw [hit] at ok
      obtain ⟨valid,need,seen⟩ := caught_iff.mp (show test.check strict = true from ok)
      exact ⟨test,hit,valid,need,Objects.Compound.run_iff.mp (exact_iff.mpr need),seen⟩
  · rintro ⟨test,hit,valid,need,_,seen⟩
    rw [hit]
    exact caught_iff.mpr ⟨valid,need,seen⟩

theorem safe_eval {source : Text} {strict : Bool} (ok : Passed strict (.eval source)) :
    ∃ test, Read.inner source = some test ∧ test.fault.valid = true ∧ test.fault.Demanded := by
  obtain ⟨_,hit,safe,need,_⟩ := ok
  exact ⟨_,hit,safe,need⟩

theorem unbound_not_global {name : String} {op : Operator} {value : V}
    (ok : (Fault.lhs name op value).valid = true) : Realm.scriptNames.contains name = false :=
  Realm.not_global ok

variable {strict : Bool}
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) := by
  exact ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  rw [Program.both,Bool.and_eq_true] at checked
  cases mode with
  | false => exact pass bind comment lex read checked.1
  | true => exact pass bind comment lex read checked.2
end JsProof.Test262.CompoundMissing
