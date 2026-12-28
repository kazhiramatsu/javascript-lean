import Test262ArrayDeleteResult

/-!
Ordinary Script with no additional harness include. The proof checks
all deletions and observations against a single callback execution.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayDelete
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
def Program.run (p : Program) : Option (Trail State × Memory) := do
  let h ← p.setup
  guard (available p.method h source)
  let tr ← ArrayCallback.run (ops p) h (request p) p.input.size
  let after ← cleanup tr.heap p.prototypeSlot
  guard (observed p tr after)
  return (tr,after)

def Complete (p : Program) (out : Trail State × Memory) :=
  ∃ h, p.setup = some h ∧ available p.method h source = true ∧
    ArrayCallback.Executes (ops p) h (request p) out.1 ∧
    out.1.events.length ≤ p.input.size ∧ cleanup out.1.heap p.prototypeSlot = some out.2 ∧
    observed p out.1 out.2 = true ∧
    (p.goal = .noSeed → out.1.result = .typeError ∧ ∀ ev ∈ out.1.events, ev.call = none)

def verify (helper : Bool) (p : Program) := !helper && p.run.isSome
def Passed (helper : Bool) (p : Program) := helper = false ∧ ∃ t, Complete p t

variable {p : Program} {r : Trail State × Memory} {helper : Bool}

theorem run_iff : p.run = some r ↔ Complete p r := by
  constructor
  · intro ok
    obtain ⟨_,start,rest⟩ := unpack ok
    obtain ⟨_,got,rest⟩ := unpack rest
    obtain ⟨_,ran,rest⟩ := unpack rest
    obtain ⟨_,cleanupRun,rest⟩ := unpack rest
    obtain ⟨_,seen,done⟩ := unpack rest
    cases done
    obtain ⟨exec,bound⟩ := ArrayCallback.run_iff.mp ran
    exact ⟨_,start,guarded got,exec,bound,cleanupRun,guarded seen,
      fun goal => no_seed exec goal (guarded seen)⟩
  · rcases r with ⟨t,after⟩
    rintro ⟨h,start,hit,exec,bound,clean,ok,_⟩
    dsimp only at clean ok
    rw [Program.run,start]
    dsimp only [Bind.bind,Option.bind]
    rw [hit,ArrayCallback.run_iff.mpr ⟨exec,bound⟩]
    dsimp only [Bind.bind,Option.bind]
    rw [clean]
    dsimp only [Bind.bind,Option.bind]
    rw [ok]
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
end JsProof.Test262.ArrayDelete
