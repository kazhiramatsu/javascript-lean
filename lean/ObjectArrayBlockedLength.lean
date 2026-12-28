import ObjectArraySetLengthCalls
import ObjectArrayBlock

/-!
A numeric write to a writable array length can partially commit.
Check the provisional descriptor and the rejected resize, then
recover both public assignment paths and the retained barrier.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Arrays.Barrier
open Values

open Assign (lengthKey)

variable {S : Type} {h t : Heap S} {i n : Nat}

def value (n : Nat) := Value.primitive (.number (.ofNat n))
def rhs (n : Nat) : Properties.Fields := {value := some (value n)}

def attempt (h : Heap S) (i n : Nat) : Option (Heap S) := do
  let o ← h.node i
  let (old,true) ← lengthOf o | none
  guard (decide (n < old))
  let _ ← Properties.define o lengthKey (provisional (rhs n) n)
  let (false,z) := resize o old n | none
  return h.setNode i z

structure Evidence (h : Heap S) (i n : Nat) (t : Heap S) : Prop where
  partialWrite : ∃ o old z, h.node i = some o ∧ lengthOf o = some (old,true) ∧
    n < old ∧ (∃ u, Properties.Applied o lengthKey (provisional (rhs n) n) u) ∧
    resize o old n = (false,z) ∧ t = h.setNode i z

theorem evidence (ok : attempt h i n = some t) : Evidence h i n t := by
  obtain ⟨o,hit,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨old,w⟩,size,rest⟩ := Assign.bind_some_iff.mp rest
  cases w with
  | false => cases rest
  | true =>
    obtain ⟨_,guarded,rest⟩ := Assign.bind_some_iff.mp rest
    have small : n < old := by
      by_cases lt : n < old
      · exact lt
      · change guard (decide (n < old)) = _ at guarded
        rw [decide_eq_false lt] at guarded
        cases guarded
    obtain ⟨u,valid,rest⟩ := Assign.bind_some_iff.mp rest
    cases eq : resize o old n with
    | mk flag z =>
      cases flag <;> rw [eq] at rest <;> cases rest
      exact ⟨o,old,z,hit,size,small,⟨u,Properties.define_iff.mp valid⟩,eq,rfl⟩

theorem writable {o : Object} {old : Nat} (size : lengthOf o = some (old,true)) :
    old ≤ maxLength ∧ ∃ x, o.own lengthKey = some (.data x true false false) := by
  rw [lengthOf] at size
  cases hit : o.own lengthKey with
  | none => rw [hit] at size; cases size
  | some d =>
    rw [hit] at size
    cases d with
    | accessor => cases size
    | data v w e c =>
      cases v with
      | primitive a =>
        cases a with
        | number x =>
          cases e <;> cases c <;> try cases size
          change (asLength x).map (fun i => (i,w)) = some (old,true) at size
          obtain ⟨j,len,eq⟩ := Assign.map_some size
          cases eq
          exact ⟨((asLength_iff _ _).mp len).1,_,rfl⟩
        | _ => cases size
      | _ => cases size

theorem Evidence.sets (ok : Evidence h i n t) (ops : SetLength.Methods S) :
    SetLength.Sets ops i (value n) h (.normal false,t) := by
  obtain ⟨o,old,z,hit,size,lt,⟨_,valid⟩,blocked,rfl⟩ := ok.partialWrite
  obtain ⟨bound,_,own⟩ := writable size
  have small := Nat.le_trans (Nat.le_of_lt lt) bound
  have number : SetLength.Converted ops.numbers (value n) h (.normal (.ofNat n),h) :=
    Objects.Strings.coerce_iff.mp rfl
  refine .write hit own ?_
  apply (SetLength.normal_iff (v:=value n) rfl).mpr
  refine ⟨_,_,_,_,o,old,true,z,number,number,SetLength.same_small small,hit,size,?_,rfl⟩
  rw [RegExpSplit.small_uint small]
  change changeSize o old true (rhs n) n = _
  rw [shrink lt valid,blocked]
  rfl

theorem Evidence.both (ok : Evidence h i n t) (ops : SetLength.Methods S) :
    SetLength.Invoked ops i (.assign false (value n)) h (.normal (value n),t) ∧
    SetLength.Invoked ops i (.assign true (value n)) h (.typeError,t) :=
  ⟨⟨_,ok.sets ops,rfl⟩,⟨_,ok.sets ops,rfl⟩⟩

theorem Evidence.retains (ok : Evidence h i n t) :
    ∃ o z k j d, h.node i = some o ∧ t.node i = some z ∧ k.arrayIndex = some j ∧
      n ≤ j ∧ d.configurable = false ∧ o.own k = some d ∧ z.own k = some d ∧
      lengthOf z = some (j+1,true) ∧ Fits z (j+1) ∧
      (∀ q, q ≠ lengthKey → eligible j q = false → z.own q = o.own q) ∧
      (∀ q, eligible (j+1) q = true → z.own q = none) := by
  obtain ⟨o,old,z,node,_,_,_,stop,rfl⟩ := ok.partialWrite
  obtain ⟨key,pos,d,what⟩ := resize_partial stop
  exact ⟨o,z,key,pos,d,node,Heap.node_setNode node _,what⟩

end JsProof.Objects.Arrays.Barrier
