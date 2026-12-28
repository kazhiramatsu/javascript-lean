import Test262ArrayCopyOrderCalls

/-!
The assertion after a copying method runs in the final heap, so the
order array sees exactly the pushes from observed getters. In the two
call form the second segment creates fresh receiver, result and log
storage. The grammar forbids access to the earlier segment's values.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCopyOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArrayCopy (Call normal Produced range resolved method compare)

def available (c : Case) (h : Memory) :=
  if c.direct then method c.call.method h source else resolved c.call.method h

def seen (h : Memory) (id : ObjectId) : Option Elements → Bool
  | some xs => compare h id xs
  | none => true

def Frame.ops (a : Frame) := range .plain (calls a.table)

def Case.run (c : Case) : Option Memory := do
  let a ← c.setup
  guard (available c a.heap)
  let (i,t) ← normal a.ops a.heap c.call (.object source)
  guard (seen t i c.result && seen t control c.order)
  return t

def Complete (c : Case) (t : Memory) :=
  ∃ a i, c.setup = some a ∧ available c a.heap = true ∧
    Produced a.ops a.heap c.call (.object source) i t ∧
    seen t i c.result = true ∧ seen t control c.order = true

def Case.check (c : Case) := c.run.isSome
def Checked (c : Case) := ∃ t, Complete c t

def verify : Program → Bool
  | .one c => c.check
  | .series a b => a.check && b.check

def Passed : Program → Prop
  | .one c => Checked c
  | .series a b => Checked a ∧ Checked b

variable {c : Case} {t : Memory} {p : Program}

theorem run_iff : c.run = some t ↔ Complete c t := by
  constructor
  · intro ok
    obtain ⟨_,setup,rest⟩ := unpack ok
    obtain ⟨_,available,rest⟩ := unpack rest
    obtain ⟨⟨_,_⟩,invoked,rest⟩ := unpack rest
    obtain ⟨_,test,last⟩ := unpack rest
    cases last
    exact ⟨_,_,setup,guarded available,ArrayCopy.normal_iff.mp invoked,
      Bool.and_eq_true_iff.mp (guarded test)⟩
  · rintro ⟨_,_,setup,available,invoked,observations⟩
    exact repack setup (repack (GeneratorMeta.entrust available)
      (repack (ArrayCopy.normal_iff.mpr invoked)
        (repack (GeneratorMeta.entrust (Bool.and_eq_true_iff.mpr observations)) rfl)))

theorem actions {m} (ok : Complete c t) (copy : c.call.method.range = some m) :
    ∃ a plan before, c.setup = some a ∧
      ArrayRange.prepare a.ops a.heap ⟨m,.object source,c.call.values⟩ =
        some (.normal plan,before) ∧
      ArrayRange.Steps a.ops before plan.script (.normal (),t) ∧ plan.script.length ≤ 16 := by
  obtain ⟨a,_,setup,_,⟨performed,_⟩,_⟩ := ok
  rw [ArrayCopy.Invoked,copy] at performed
  obtain ⟨_,done,limit⟩ := performed
  obtain ⟨_,_,prep,_,steps,amount⟩ := ArrayRange.success done
  exact ⟨a,_,_,setup,prep,steps,amount ▸ limit⟩

theorem checked_iff : c.check = true ↔ Checked c := by
  constructor
  · intro ok
    unfold Case.check at ok
    cases step : c.run with
    | none => rw [step] at ok;cases ok
    | some t => exact ⟨t,run_iff.mp step⟩
  · rintro ⟨t,ok⟩
    rw [Case.check,run_iff.mpr ok];rfl

theorem verify_iff : verify p = true ↔ Passed p := by
  cases p with
  | one => exact checked_iff
  | series => rw [verify,Passed,Bool.and_eq_true,checked_iff,checked_iff]

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,verify_iff.mp ok⟩
end JsProof.Test262.ArrayCopyOrder
