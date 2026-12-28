import Test262ArrayFormalsTrace

/-!
Whole-script acceptance connects ordinary indexed stores and the
function's length descriptor to both reduction algorithms.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFormals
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
open Defaults (Formal arity)
open FunctionMetadata (FunctionValue)
def success (tr : Trail State) :=
  match tr.result with
  | .normal _ => !tr.heap.extra.bad && checkedField tr.heap global resultKey (flag true)
  | _ => false

def Program.run (p : Program) : Option (Trail State) := do
  let h ← p.setup
  guard (usable p h)
  let tr ← ArrayCallback.run (ops p) h (request p) (arity p.formals)
  guard (success tr)
  return tr

def Complete (p : Program) (r : Trail State) :=
  ∃ h, p.setup = some h ∧ usable p h = true ∧
    ArrayCallback.Executes (ops p) h (request p) r ∧ success r = true ∧
    (∀ ev ∈ r.events, ev.index < arity p.formals ∧
      ∀ fn, ev.call = some fn → Called p ev fn)

def verify (helper : Bool) (p : Program) := !helper && p.run.isSome
def Passed (helper : Bool) (p : Program) := helper = false ∧ ∃ t, Complete p t

variable {p : Program} {r : Trail State} {helper : Bool}

theorem result_read (ok : success r = true) :
    Get IteratorCells.invoke r.heap global resultKey (.object global)
      r.heap.nodes.length (.normal (flag true),r.heap) := by
  cases result : r.result <;> rw [success,result] at ok
  · exact checked_get (Bool.and_eq_true_iff.mp ok).2
  all_goals cases ok

theorem run_iff : p.run = some r ↔ Complete p r := by
  constructor
  · intro ok
    obtain ⟨_,start,rest⟩ := unpack ok
    obtain ⟨_,use,rest⟩ := unpack rest
    obtain ⟨_,ran,rest⟩ := unpack rest
    obtain ⟨_,seen,done⟩ := unpack rest
    cases done
    obtain ⟨exec,_⟩ := ArrayCallback.run_iff.mp ran
    have path := visits start (guarded use) exec
    exact ⟨_,start,guarded use,exec,guarded seen,fun _ mem =>
      ⟨below path mem,fun _ called => callback_args (guarded use) path mem called⟩⟩
  · rintro ⟨h,start,yes,exec,ok,_⟩
    have bound : r.events.length ≤ arity p.formals := (visits start yes exec).bound
    rw [Program.run,start]
    dsimp only [Bind.bind,Option.bind]
    rw [yes,ArrayCallback.run_iff.mpr ⟨exec,bound⟩]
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
end JsProof.Test262.ArrayFormals
