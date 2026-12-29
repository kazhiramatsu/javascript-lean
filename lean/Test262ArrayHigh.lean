import Test262ArrayHighRead
import Test262ArrayHighRun

/-!
Bind the complete input and comparison helper selection to a single
unbounded trace. Fuel bounds work on affected slots only. A failed or
unsupported operation can never stand in for an expected JS exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHigh
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish nat)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open ArrayReserve (Size)
set_option exponentiation.threshold 4096
open ArrayReserve (Memory Locals src target ctor proto handler trap numeric)
open Iteration

def execute (p : Script) : Option State := do
  let h ← setup p.start
  run {heap := h} p.actions

def verify (lists : Bool) (p : Script) :=
  decide (p.actions.any Command.list = lists) && (execute p).isSome

def Passed (lists : Bool) (p : Script) : Prop :=
  p.actions.any Command.list = lists ∧
    ∃ h t, Built p.start h ∧ Steps {heap := h} p.actions t

theorem sound {lists : Bool} {p : Script} (ok : verify lists p = true) : Passed lists p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  cases ran : execute p with
  | none =>
    have someResult := ok.2
    rw [ran] at someResult
    cases someResult
  | some t =>
    obtain ⟨_,first,rest⟩ := unpack ran
    exact ⟨_,t,built first,executed rest⟩

def Pass (lists strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed lists p

theorem passBoth {src header body : String} {ts : Tokens} {p : Script} {lists : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify lists p = true) (mode : Bool) : Pass lists mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩
end JsProof.Test262.ArrayHigh
