import Test262ArgumentLengthView
import Test262FunctionThisRun
import Test262Methods

/-! ECMA-262 §§10.4.4 and 13.2.4. The observed indices of the fresh
arguments object and of the dense array used by the assertions. -/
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

def vector (vs : List V) : Object :=
  Arrays.build none vs.length (vs.map some)

theorem materialized {vs : List V} (room : vs.length ≤ Arrays.maxLength) :
    Arrays.literal none (vs.map some) = some (vector vs) := by
  rw [Arrays.literal,List.length_map,ite_eq_left room]
  rfl

theorem vector_slot {vs : List V} {i : Nat} (room : vs.length ≤ Arrays.maxLength)
    (ix : i < Arrays.maxLength) :
    (vector vs).own (indexKey i) = (Arguments.atIndex vs i).map Descriptor.fresh := by
  have size : (vs.map some).length ≤ Arrays.maxLength := by rw [List.length_map]; exact room
  rw [vector,Arrays.build_slot _ _ size ix,Arguments.actual_slot]

theorem frame_slot {vs : List V} {i : Nat} (strict : Bool) (room : vs.length ≤ Arrays.maxLength)
    (ix : i < Arrays.maxLength) :
    (ArgumentLengthView.actual strict vs).own (indexKey i) =
      (Arguments.atIndex vs i).map Descriptor.fresh := by
  have disjoint : indexKey i ≠ calleeKey := by
    intro eq
    have ok := Arrays.indexKey_parses ix
    rw [eq] at ok
    cases ok
  rw [ArgumentLengthView.actual,withMethods,
    Object.own_put_other _ (show indexKey i ≠ .symbol 0 from by intro eq; cases eq),
    Object.own_put_other _ disjoint]
  exact Arguments.initial_index _ _ _ room ix

def same := Test262.Properties.same

def matching : List V → List V → Bool
  | [],[] => true
  | x::xs,y::ys => same x y && matching xs ys
  | _,_ => false

theorem matched {xs ys} (ok : matching xs ys = true) :
    xs.length = ys.length ∧ ∀ i, i < ys.length →
      ∃ x y, Arguments.atIndex xs i = some x ∧ Arguments.atIndex ys i = some y ∧ same x y = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,fun i h => False.elim (Nat.not_lt_zero i h)⟩
    | cons _ _ => cases ok
  | cons x xs ih =>
    cases ys with
    | nil => cases ok
    | cons y ys =>
      obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨len,checked⟩ := ih rest
      refine ⟨congrArg Nat.succ len,?_⟩
      intro i bound
      cases i with
      | zero => exact ⟨x,y,rfl,rfl,eq⟩
      | succ i => exact checked i (Nat.lt_of_succ_lt_succ bound)

end JsProof.Test262.FunctionCallVectors
