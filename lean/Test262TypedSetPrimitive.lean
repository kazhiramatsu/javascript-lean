import Test262TypedSetPrimitiveTrace

/-!
Bind a positive result or a concrete counterexample to the complete
input. A negative witness requires a successful parse and replay and
exhibits both the measured result and the contradicted assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetPrimitive
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)

open TypedSetGate (Origin Claim Call sample secondary layout isBig Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
open TypedSetStore (Edit Edits image Hooks Concrete Representative)
open TypedStaticStore (record)
open TypedSetGate (isBig)
open TypedSetGate.Read (create literal endOf)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩


def body (s : String) : Option Program :=
  match lexAll s with
  | .ok ts => parse ts
  | _ => none

def Correct (s : String) := ∃ p, body s = some p ∧ Passed p

structure Mismatch (s : String) (actual expected : Result) : Prop where
  differs : actual ≠ expected
  witness : ∃ p a, body s = some p ∧ p.tasks = [a] ∧
    a.expected = expected ∧ Executes p.k a actual

def dispute (s : String) : Option (Result × Result) := do
  let p ← body s
  guard (decide (p.k ≠ .all))
  let [a] := p.tasks | none
  let y ← a.actual p.k
  guard (decide (y ≠ a.expected))
  return (y,a.expected)

variable {s : String} {p : Program} {x y : Result}

theorem checked (ok : (body s).any verify = true) : Correct s := by
  cases eq : body s with
  | none => rw [eq] at ok;cases ok
  | some p => rw [eq] at ok;exact ⟨_,eq,verified ok⟩

theorem Correct.modes (good : Correct s) (bind : s = "" ++ s) (mode : Bool) : Pass mode (script mode s) := by
  obtain ⟨p,read,done⟩ := good
  rw [body] at read
  cases tokens : lexAll s with
  | error => rw [tokens] at read;cases read
  | ok ts =>
    rw [tokens] at read
    exact ⟨ts,p,lexedWith lexAll bind rfl tokens mode,read,done⟩

theorem disputed (ok : dispute s = some (x,y)) : Mismatch s x y := by
  obtain ⟨p,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,single,batch⟩ := Assign.bind_some_iff.mp rest
  cases size : p.tasks with
  | nil => rw [size] at batch;cases batch
  | cons a tail =>
    rw [size] at batch
    cases tail with
    | cons => cases batch
    | nil =>
      obtain ⟨_,observed,left⟩ := Assign.bind_some_iff.mp batch
      obtain ⟨_,different,same⟩ := Assign.bind_some_iff.mp left
      cases same
      exact ⟨of_decide_eq_true (guarded different),p,a,read,size,rfl,
        executed (of_decide_eq_true (guarded single)) observed⟩

theorem Mismatch.refutes (bad : Mismatch s x y) : ¬ Correct s := by
  obtain ⟨p,a,read,shape,expected,actual⟩ := bad.witness
  rintro ⟨q,other,_,_,ok⟩
  have eq := Option.some.inj (other.symm.trans read)
  subst q
  have agree := ok a (by rw [shape];exact .head _)
  exact bad.differs ((actual.unique agree).trans expected)
end JsProof.Test262.TypedSetPrimitive
