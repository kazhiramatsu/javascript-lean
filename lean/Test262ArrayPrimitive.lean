import Test262ArrayPrimitiveCheck

/-!
A successful source check covers every independent trial and
every observation. No test is accepted from a failed parse.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrimitive
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open Arrays

def verify (helper : Bool) (p : Program) : Bool :=
  (!helper && !p.trials.isEmpty) && p.trials.all Trial.check

def Passed (helper : Bool) (p : Program) :=
  (helper = false ∧ p.trials.isEmpty = false) ∧ ∀ x ∈ p.trials, x.Valid

variable {helper : Bool} {p : Program}

theorem verify_iff : verify helper p = true ↔ Passed helper p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true',
    Values.checked_all]
  constructor
  · rintro ⟨scope,ok⟩
    exact ⟨scope,fun x mem => check_iff.mp (ok x mem)⟩
  · rintro ⟨scope,ok⟩
    exact ⟨scope,fun x mem => check_iff.mpr (ok x mem)⟩

theorem length_assignment {m : Methods} {claim : Claim}
    (ok : Passed helper p) (member : Trial.mk m .assignLength claim ∈ p.trials) :
    ∃ out, (∀ strict, SetLength.Invoked (ops m) receiver (.assign strict rhs) (initial m) out) ∧
      Observed claim out := by
  obtain ⟨out,ran,verified⟩ := ok.2 _ member
  exact ⟨out,Assigned.each_mode ran,verified⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verify_iff.mp checked⟩
end JsProof.Test262.ArrayPrimitive
