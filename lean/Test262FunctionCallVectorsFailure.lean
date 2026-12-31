import Test262FunctionCallVectorsBody

/-! The outer apply invokes the call intrinsic with an empty list. The inner call performs the IsCallable check before entering a function body. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionCallVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open DescriptorScripts (Store)
open FunctionThis (Family ctor target)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

def emptyBody : FunctionDispatch.Invoke DescriptorScripts.State :=
  fun h _ _ _ => some (.normal .undef,h)

def firstRest : List V → V × List V
  | [] => (.undef,[])
  | x::xs => (x,xs)

def callIntrinsic : FunctionDispatch.Invoke DescriptorScripts.State :=
  fun h _ receiver supplied =>
    let (arg,vs) := firstRest supplied
    FunctionDispatch.run enabled noList emptyBody h arg (.call vs) receiver

def rejected : V → Bool
  | .object i => !(enabled realm i)
  | _ => true

theorem denied {x} (ok : rejected x = true) :
    FunctionDispatch.run enabled noList callIntrinsic realm x (.apply .undef) (.object target) =
      some (.typeError,realm) := by
  apply (FunctionDispatch.callable (show enabled realm target = true from by rfl')).mpr
  apply FunctionDispatch.Forwarded.called (vs := []) (t := realm) rfl
  apply FunctionDispatch.noncallable
  intro i eq
  cases eq
  change (!(enabled realm i)) = true at ok
  cases e : enabled realm i
  · rfl
  · rw [e] at ok; cases ok

def forEach (test : V → Bool) (vs : List V) : Bool :=
  decide (vs.length ≤ Arrays.maxLength) && vs.all test

def Each (P : V → Prop) (vs : List V) :=
  Arrays.literal none (vs.map some) = some (vector vs) ∧
  Arrays.lengthOf (vector vs) = some (vs.length,true) ∧
  ∀ i, i < vs.length → ∃ v, (vector vs).own (indexKey i) = some (.fresh v) ∧ P v

theorem all_items {test : V → Bool} {vs : List V} (ok : vs.all test = true)
    (i : Nat) (ix : i < vs.length) :
    ∃ v, Arguments.atIndex vs i = some v ∧ test v = true := by
  induction vs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i ix)
  | cons v vs ih =>
    obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => exact ⟨v,rfl,yes⟩
    | succ j => exact ih rest j (Nat.lt_of_succ_lt_succ ix)

theorem each {test vs} {P : V → Prop} (sound : ∀ {v}, test v = true → P v)
    (ok : forEach test vs = true) : Each P vs := by
  obtain ⟨room,done⟩ := Bool.and_eq_true_iff.mp ok
  have small := of_decide_eq_true room
  have material := materialized small
  have size := (Arrays.literal_length material).1
  rw [List.length_map] at size
  refine ⟨material,size,?_⟩
  intro i ix
  obtain ⟨v,got,yes⟩ := all_items done i ix
  refine ⟨v,?_,sound yes⟩
  rw [vector_slot small (Nat.lt_of_lt_of_le ix small),got]
  rfl

def ThrowsAt (x : V) :=
  FunctionDispatch.run enabled noList callIntrinsic realm x (.apply .undef) (.object target) =
    some (.typeError,realm)

end JsProof.Test262.FunctionCallVectors
