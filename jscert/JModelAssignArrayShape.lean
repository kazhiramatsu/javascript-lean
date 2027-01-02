import JModelAssignArrayKeys

/-! Invert any actual assignment to a branded array. The successful
presence of a write event witnesses an existing object and length,
without an independent well-formedness hypothesis. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayTransfer
open Objects (Heap Object ObjectId Descriptor Key)
open Objects.Assign (program lengthKey indexKey)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist runs_iff)
open Flow.Linear.Commands (receipt exact_run)
open Flow.PropertyTransfer (Handler Handles)
open Test262.ArrayAssignments (V Realm isArray named methods)
variable {i : ObjectId} {h u t : Realm} {k : Key} {v : V}
open Test262.ArrayAssignments (rangeError)
open Objects.Arrays (lengthOf writeLength writeElement store asLength resize)
variable {reply : Objects.Completion Bool}

theorem shape (array : isArray h i = true) (hit : methods.write h i k v = some (reply,t)) :
    ∃ o n w, h.node i = some o ∧ o.prototype = none ∧ lengthOf o = some (n,w) ∧
      ((k = lengthKey ∧ writeLength rangeError h i o n w v = some (reply,t)) ∨
       (k ≠ lengthKey ∧ (∀ g s e c, o.own k ≠ some (.accessor g s e c)) ∧
          store h i (writeElement o n w k v) = (reply,t))) := by
  dsimp only [methods,Objects.Arrays.methods] at hit
  rw [ite_eq_left array,Objects.Arrays.write] at hit
  cases node : h.node i with
  | none => rw [node] at hit; cases hit
  | some o =>
    rw [node] at hit
    dsimp only at hit
    cases proto : o.prototype with
    | some => rw [proto] at hit; cases hit
    | none =>
      rw [proto] at hit
      cases size : lengthOf o with
      | none => rw [size] at hit; cases hit
      | some p =>
        obtain ⟨n,w⟩ := p
        rw [size] at hit
        refine ⟨o,_,_,rfl,proto,size,?_⟩
        dsimp only at hit
        by_cases key : k = lengthKey
        · rw [ite_eq_left key] at hit
          exact .inl ⟨key,hit⟩
        rw [ite_eq_right key] at hit
        refine .inr ⟨key,?_,?_⟩
        · intro g s e c no
          rw [no] at hit
          cases hit
        · rcases desc : o.own k with _|⟨_|_⟩ <;> rw [desc] at hit
          · exact Option.some.inj hit
          · exact Option.some.inj hit
          · cases hit

theorem length_shape {o n w} (hit : writeLength rangeError h i o n w v = some (reply,t)) :
    (w = false ∧ reply = .normal false ∧ t = h) ∨
    ∃ x, w = true ∧ v = .primitive (.number x) ∧
      ((asLength x = none ∧ reply = .throwValue (.object h.nodes.length) ∧
        t = (rangeError h).2) ∨
      ∃ m, asLength x = some m ∧ store h i (resize o n m) = (reply,t)) := by
  cases w with
  | false => cases hit; exact .inl ⟨rfl,rfl,rfl⟩
  | true =>
    cases v with
    | primitive d =>
      cases d with
      | number x =>
        refine .inr ⟨x,rfl,rfl,?_⟩
        rw [writeLength] at hit
        cases size : asLength x <;> rw [size] at hit
        · cases hit; exact .inl ⟨rfl,rfl,rfl⟩
        · exact .inr ⟨_,rfl,Option.some.inj hit⟩
      | _ => cases hit
    | _ => cases hit

theorem brand {b} (array : isArray h i = true) (hit : methods.write h i k v = some (.normal b,t)) :
    isArray t i = true ∧ h.extra = t.extra ∧ ∀ j, j ≠ i → t.node j = h.node j := by
  obtain ⟨o,n,w,_,_,_,cases⟩ := shape array hit
  rcases cases with ⟨_,len⟩|⟨_,_,eq⟩
  · rcases length_shape len with ⟨_,_,rfl⟩|⟨x,_,_,⟨_,no,_⟩|⟨_,_,eq⟩⟩
    · exact ⟨array,rfl,fun _ _ => rfl⟩
    · cases no
    · cases eq; exact ⟨array,rfl,fun _ ne => Heap.node_setNode_other h ne _⟩
  · cases eq; exact ⟨array,rfl,fun _ ne => Heap.node_setNode_other h ne _⟩

end JsProof.JSCert.Registered.ArrayTransfer
