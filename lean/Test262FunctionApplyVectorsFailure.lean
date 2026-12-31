import Test262FunctionApplyVectorsHeap

/-! The second positional argument of apply is ignored for callability failures even when that argument itself cannot be used as an array-like object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionApplyVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)

open FunctionThis (Family)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)
open FunctionCallVectors (same)
open FunctionDispatch.Effects (applyWith returned_iff Failed failed_iff)

def select (xs : List V) : V × V :=
  match xs with
  | [] => (.undef,.undef)
  | [v] => (v,.undef)
  | v::array::_ => (v,array)

def nested : FunctionDispatch.Invoke State := fun h _ receiver actuals =>
  let (arg,array) := select actuals
  applyWith .function callable basic 32 done h receiver arg array

def supplied (xs : List V) := initial (FunctionCallVectors.vector xs)

def nonFunction : V → Bool
  | .object i => !(i == 10)
  | _ => true

theorem fails_first {x} (bad : nonFunction x = true) (h : World) (arg array : V) :
    applyWith .function callable basic 32 done h x arg array = some (.typeError,h) := by
  apply FunctionDispatch.Effects.blocked
  intro i eq
  cases eq
  change (!(callable h i)) = true at bad
  cases yes : callable h i
  · rfl
  · rw [yes] at bad; cases bad

theorem blocked {x xs} (bad : nonFunction x = true)
    (read : Collected basic (supplied xs) 4 32 xs (supplied xs)) :
    applied basic 32 nested (supplied xs) x = some (.typeError,supplied xs) := by
  apply (FunctionDispatch.callable (show callable (supplied xs) 10 = true from by rfl)).mpr
  exact .called (vs := xs) (t := supplied xs) (collected_iff.mpr read) (fails_first bad _ _ _)

def nonList : V → Bool
  | .primitive (.number _) | .primitive (.text _) | .primitive (.flag _) => true
  | _ => false

theorem failed_list {x} (bad : nonList x = true) (h : World) :
    applyWith .function callable basic 32 done h targetId selfId x = some (.typeError,h) := by
  cases x with
  | object | symbol => cases bad
  | primitive p => cases p <;> first | rfl | cases bad

def throwing (e : V) : Calls State
  | 11,.object 4,[],h => (.throwValue e,h)
  | _,_,_,h => (.typeError,h)

def aborting := initial {node with properties := [(lengthKey,.accessor (some 11) none true true)]}

theorem abort (e : V) :
    applied (searchWith (throwing e)) 32 done aborting selfId =
      some (.throwValue e,aborting) := by rfl'

end JsProof.Test262.FunctionApplyVectors
