import ObjectArrayOf

/-!
Complete decomposition by the first failing operation. On success
there is one ordered DefineOwnProperty chain covering all arguments,
followed by the sole length assignment. A failed index has only its
successful prefix and the actual post-trap or post-rejection heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration.ArrayOf
open Values

variable {S : Type}

inductive Defined (ops : Ops S) (i : ObjectId) : Heap S → Nat → List Value → Heap S → Prop where
  | done : Defined ops i h k [] h
  | step : ops.define h i k x = some (.normal (),t) → Defined ops i t (k+1) xs u →
      Defined ops i h k (x::xs) u

variable {ops : Ops S} {h t : Heap S} {i k j : Nat} {c : Value}
  {xs : List Value} {out : End S}

theorem Defined.each (steps : Defined ops i h k xs t) {x tail}
    (atIndex : xs.drop j = x :: tail) :
    ∃ before after, ops.define before i (k+j) x = some (.normal (),after) ∧
      Defined ops i after (k+j+1) tail t := by
  induction steps generalizing j with
  | done => cases j <;> cases atIndex
  | step first rest ih =>
    cases j with
    | zero => cases atIndex;exact ⟨_,_,first,rest⟩
    | succ j =>
      have next := ih (j:=j) atIndex
      rw [Nat.succ_add] at next
      rw [Nat.add_succ]
      exact next

theorem Writes.ends (chain : Writes ops i h k xs out)
    (last : out.site = .length ∨ out.site = .complete) :
    ∃ t r, Defined ops i h k xs t ∧
      ops.finish t i (k+xs.length) = some (r,out.heap) ∧ out = close i out.heap r := by
  induction chain with
  | @finish h k status t final =>
    cases status <;> exact ⟨_,_,.done,final,rfl⟩
  | step first _ ih =>
    obtain ⟨t,r,steps,final,eq⟩ := ih last
    rw [List.length_cons,Nat.add_comm _ 1,← Nat.add_assoc]
    exact ⟨_,_,.step first steps,final,eq⟩
  | rejected _ | thrown _ => rcases last with l|l <;> cases l

theorem Writes.normal {v : Value} (chain : Writes ops i h k xs out)
    (returns : out.status = .normal v) : out.site = .complete ∧ v = .object i := by
  induction chain with
  | @finish h k status t final =>
    cases status <;> cases returns
    exact ⟨rfl,rfl⟩
  | step _ _ ih => exact ih returns
  | rejected _ | thrown _ => cases returns

theorem Executes.returns {v : Value} (run : Executes ops h c xs out)
    (normal : out.status = .normal v) :
    out.site = .complete ∧
    ∃ i site t z, v = .object i ∧ Started ops h c xs.length site (.normal i,t) ∧
      Defined ops i t 0 xs z ∧ ops.finish z i xs.length = some (.normal (),out.heap) := by
  cases run with
  | result init chain =>
    obtain ⟨done,id⟩ := chain.normal normal
    obtain ⟨z,r,steps,last,eq⟩ := chain.ends (.inr done)
    rw [Nat.zero_add] at last
    rw [eq] at done
    cases r with
    | normal a =>
      cases a
      refine ⟨?_,_,_,_,_,id,init,steps,last⟩
      rw [eq];rfl
    | _ => cases done
  | _ => cases normal

def Failed (r : Completion Unit) (o : Completion Value) : Prop :=
  (r = .typeError ∧ o = .typeError) ∨ ∃ e, r = .throwValue e ∧ o = .throwValue e

theorem Writes.interrupted (chain : Writes ops i h k xs out) (atKey : out.site = .index j) :
    ∃ before x tail z r, xs = before ++ x::tail ∧ j = k+before.length ∧
      Defined ops i h k before z ∧ ops.define z i j x = some (r,out.heap) ∧ Failed r out.status := by
  induction chain with
  | @finish h k status t final => cases status <;> cases atKey
  | @step h k x t xs u first _ ih =>
    obtain ⟨prior,v,tail,z,r,all,pos,steps,fail,abrupt⟩ := ih atKey
    refine ⟨x::prior,v,tail,z,r,?_,?_,.step first steps,fail,abrupt⟩
    · rw [all];rfl
    · rw [List.length_cons,Nat.add_comm _ 1,← Nat.add_assoc,pos]
  | rejected refused =>
    cases atKey
    exact ⟨[],_,_,_,_,rfl,rfl,.done,refused,.inl ⟨rfl,rfl⟩⟩
  | thrown raised =>
    cases atKey
    exact ⟨[],_,_,_,_,rfl,rfl,.done,raised,.inr ⟨_,rfl,rfl⟩⟩

end JsProof.Objects.Iteration.ArrayOf
