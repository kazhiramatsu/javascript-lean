import Test262ArrayCreatedLoop

/-!
Verify on the actual method output and the post-call heap. All
assertions, not just the callback, contribute to the final verdict.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCreated
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open Compound.ArithmeticNumber (sum product quotient remainder)
def Goal.run (h : Memory) (i : Nat) : Goal → Option Memory
  | .slots n checks =>
    if ArrayDelete.Goal.check h (.object i) (.slots n checks) then some h else none
  | .change k delta => ArrayCreated.change h i k delta
  | .remove k => ArrayCreated.remove h i k
  | .descriptor n k f => ArrayCreated.descriptor h i n k f
  | .loop needle => ArrayCreated.loop h i needle

def start (p : Program) := ArrayInherited.lookup p.method p.input.direct source p.initial

def finish (p : Program) (tr : Trail State) : Option Memory := do
  let .normal (.object i) := tr.result | none
  guard (!tr.heap.extra.bad)
  p.goal.run tr.heap i

def Program.run (p : Program) : Option (Trail State × Memory) := do
  guard (start p)
  let tr ← ArrayCallback.run (ops p) p.initial (request p) p.input.size
  return (tr,← finish p tr)

def Complete (p : Program) (r : Trail State × Memory) :=
  start p = true ∧ ArrayCallback.Executes (ops p) p.initial (request p) r.1 ∧
    r.1.events.length ≤ p.input.size ∧
    ∃ i, r.1.result = .normal (.object i) ∧ r.1.heap.extra.bad = false ∧
      p.goal.run r.1.heap i = some r.2

def verify (helper : Bool) (p : Program) := !helper && p.run.isSome
def Passed (helper : Bool) (p : Program) := helper = false ∧ ∃ t, Complete p t

variable {p : Program} {r : Trail State × Memory} {helper : Bool}

theorem finish_iff {tr h} : finish p tr = some h ↔
    ∃ i, tr.result = .normal (.object i) ∧ tr.heap.extra.bad = false ∧
      p.goal.run tr.heap i = some h := by
  constructor
  · intro ok
    cases status : tr.result <;> rw [finish,status] at ok
    · next v =>
      cases v with
      | object i =>
        obtain ⟨_,good,done⟩ := unpack ok
        exact ⟨i,rfl,by simpa only [Bool.not_eq_true'] using guarded good,done⟩
      | _ => cases ok
    all_goals cases ok
  · rintro ⟨i,answer,good,done⟩
    rw [finish,answer,good]
    exact done

theorem run_iff : p.run = some r ↔ Complete p r := by
  constructor
  · intro ok
    obtain ⟨_,hit,rest⟩ := unpack ok
    obtain ⟨_,ran,rest⟩ := unpack rest
    obtain ⟨_,seen,done⟩ := unpack rest
    cases done
    obtain ⟨exec,bound⟩ := ArrayCallback.run_iff.mp ran
    exact ⟨guarded hit,exec,bound,finish_iff.mp seen⟩
  · rcases r with ⟨t,after⟩
    rintro ⟨yes,exec,bound,checked⟩
    have done : finish p t = some after := finish_iff.mpr checked
    rw [Program.run,yes,ArrayCallback.run_iff.mpr ⟨exec,bound⟩]
    dsimp only [Bind.bind,Option.bind]
    rw [done]
    rfl

theorem verify_iff : verify helper p = true ↔ Passed helper p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨ok,done⟩
    cases hit : p.run with
    | none => rw [hit] at done; cases done
    | some t => exact ⟨ok,t,run_iff.mp hit⟩
  · rintro ⟨ok,t,done⟩
    rw [run_iff.mpr done]
    exact ⟨ok,rfl⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verify_iff.mp checked⟩
end JsProof.Test262.ArrayCreated
