import Test262TypedArrayInstance
import Test262AsyncFromSyncSyntax

/-!
The callback records one increment for each factory/constructor pair. Concrete names and identities are injective. The histogram and its sum stay within exact integer range. The quotient is an exact integer for every feature combination.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessRoster
open Objects TypedArrays
open TypedArrayFamily (Family Features Factory address projection)
open TypedArrayBrands (abstractId)
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

abbrev numeric (half : Bool) := Family.elements half .numeric
abbrev Visit := Factory × Element

def order (half : Bool) : List Factory → List Visit
  | [] => []
  | f::fs => (numeric half).map (fun c => (f,c)) ++ order half fs

def count (c : Element) : List Visit → Nat
  | [] => 0
  | (_,e)::xs => (if c = e then 1 else 0) + count c xs

theorem byName (a b : Element) : a.name = b.name ↔ a = b := by
  cases a <;> cases b <;> decide

theorem byReference (a b : Element) : address .constructor a = address .constructor b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem names (e : Element) :
    TypedArrayFamily.own e .constructor (.named "name") =
      some (TypedArrayFamily.Field.descriptor e .name) := rfl

theorem shared (e : Element) :
    let key := TypedArrayBrands.Member.named "name"
    ∃ o, (projection e .constructor key).node (address .constructor e) = some o ∧
    o.prototype = some abstractId ∧ TypedArrayInstances.initial.callable (.object abstractId) = true :=
  ⟨_,TypedArrayFamily.holder_node e .constructor _,TypedArrayFamily.prototype_link _ _ _,rfl⟩

theorem counted (e : Element) (xs ys) : count e (xs ++ ys) = count e xs + count e ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons p rest ih =>
    obtain ⟨f,c⟩ := p
    rw [List.cons_append,count,count,ih,Nat.add_assoc]

theorem once {c half} (inFamily : c ∈ numeric half) (f : Factory) :
    count c ((numeric half).map (fun e => (f,e))) = 1 := by
  have avail := (TypedArrayFamily.Family.admitted .numeric c half).mp inFamily
  cases half <;> cases c <;> first | rfl | (cases avail.1;done) | cases avail.2 with
    | inl h => cases h
    | inr h => exact (h rfl).elim

theorem per_constructor {c half} (inFamily : c ∈ numeric half) (fs) :
    count c (order half fs) = fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [order,counted,once inFamily,ih,List.length_cons,Nat.add_comm]

theorem total (half fs) :
    (order half fs).length = fs.length * (numeric half).length := by
  induction fs with
  | nil => exact (Nat.zero_mul _).symm
  | cons f fs ih =>
    rw [order,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem limits (features : Features) : 4 ≤ features.factories.length ∧ features.factories.length ≤ 9 := by
  obtain ⟨it,rab,lock⟩ := features
  cases it <;> cases rab <;> cases lock <;> decide

structure Distribution (half : Bool) (features : Features) : Prop where
  more : (numeric half).length < (order half features.factories).length
  bound : (order half features.factories).length ≤ 90
  quotient : (order half features.factories).length / (numeric half).length = features.factories.length
  counts : ∀ c ∈ numeric half, count c (order half features.factories) =
    (order half features.factories).length / (numeric half).length

theorem distribution (half features) : Distribution half features := by
  have size : 0 < (numeric half).length ∧ (numeric half).length ≤ 10 := by cases half <;> decide
  have exactRatio := (congrArg (fun n => n / (numeric half).length) (total half features.factories)).trans
    (Nat.mul_div_cancel _ size.1)
  refine ⟨?_,?_,exactRatio,fun _ inFamily => (per_constructor inFamily _).trans exactRatio.symm⟩
  · have extra : 1 < features.factories.length := Nat.le_trans (by decide : 2 ≤ 4) (limits features).1
    have less := Nat.mul_lt_mul_of_pos_right extra size.1
    rw [Nat.one_mul] at less
    rw [total]
    exact less
  · rw [total];exact Nat.mul_le_mul (limits features).2 size.2

end JsProof.Test262.HarnessRoster
