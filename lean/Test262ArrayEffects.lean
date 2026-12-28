import Test262ArrayEffectsResult

/-!
A witness of complete execution accounts for setup, the entire
visit trace and every source observation. No exhausted execution or
unresolved name can count as success.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEffects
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
def Program.run (p : Program) : Option (Trail State) := do
  let h ← p.setup
  let r ← ArrayCallback.run (ops p) h p.request 32
  guard (observes p r)
  return r

def Complete (p : Program) (r : Trail State) :=
  ∃ h, p.setup = some h ∧ ArrayCallback.Executes (ops p) h p.request r ∧
    r.events.length ≤ 32 ∧ Observed p r

def verify (helper : Bool) (p : Program) := !helper && p.run.isSome

def Passed (helper : Bool) (p : Program) :=
  helper = false ∧ ∃ r, Complete p r

variable {p : Program} {r : Trail State} {helper : Bool}

theorem run_iff : p.run = some r ↔ Complete p r := by
  constructor
  · intro ok
    obtain ⟨h,start,run⟩ := unpack ok
    obtain ⟨_,ran,rest⟩ := unpack run
    obtain ⟨_,seen,eq⟩ := unpack rest
    cases eq
    obtain ⟨done,room⟩ := ArrayCallback.run_iff.mp ran
    exact ⟨h,start,done,room,observed_iff.mp (guarded seen)⟩
  · rintro ⟨h,start,exec,bound,seen⟩
    rw [Program.run,start]
    dsimp only [Bind.bind,Option.bind]
    rw [ArrayCallback.run_iff.mpr ⟨exec,bound⟩]
    dsimp only [Bind.bind,Option.bind]
    rw [observed_iff.mpr seen]; rfl

theorem complete_effects {ev : ArrayCallback.Event} {fn}
    (ok : Complete p r) (logged : ev ∈ r.events) (called : ev.call = some fn) :
    ∃ start finish, Called p start fn finish := by
  obtain ⟨_,_,ran,_⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,witness⟩ := event_body ran logged called
  exact ⟨_,_,witness⟩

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
end JsProof.Test262.ArrayEffects
