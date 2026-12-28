import Test262TypedStaticMapResult

/-!
The mode-sensitive receipts use only the requested Script mode.
A two-mode receipt derives its two results from separate evaluations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticMap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat)
open TypedCtorProto.Read (ending)
open TypedArrays.Static (Context Ops Runs run End Compatible)
open TypedArrays.Species (number)
open TypedStaticValues (State Memory Source Batch mapId Supported allocated Views)
open TypedStaticGate (ordinary)
open TypedArrayStates (targetId target)
open Assign (lengthKey indexKey)
open Iteration.Indexed (read)

def verify (p : Program) := verifyMode false p && verifyMode true p

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p strict

theorem passOne {raw header body : String} {ts : Tokens} {p : Program} {mode : Bool}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verifyMode mode p = true) : Pass mode (script mode raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,verified ok⟩

theorem passBoth {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode raw) := by
  obtain ⟨sloppy,strict⟩ := Bool.and_eq_true_iff.mp ok
  cases mode with
  | false => exact passOne bind comment lex parsed sloppy
  | true => exact passOne bind comment lex parsed strict
end JsProof.Test262.TypedStaticMap
