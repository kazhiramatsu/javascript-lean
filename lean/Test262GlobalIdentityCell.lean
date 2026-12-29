import Test262GlobalPrimitiveVars
import ObjectCallConstruct

/-!
Save and restore an ordinary writable global through a distinct Script var. The intermediate heap contains the temporary value and the original reference. A normal finally keeps the first statement's completion and the last statement's heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalIdentity
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey Store)
open Constants (Identity Addresses Site)

abbrev V := Objects.Value

def Own (h : Heap S) (i : ObjectId) (k : Key) (v : V) (w e c : Bool) : Prop :=
  ∃ o, h.node i = some o ∧ o.own k = some (.data v w e c)

variable {h t : Heap S} {i : ObjectId} {k q : Key} {v old : V} {e c : Bool}

theorem Own.load (entry : Own h i k v w e c) (call : Calls S) :
    Get call h i k (.object i) 1 (.normal v,h) := by
  obtain ⟨o,node,slot⟩ := entry
  exact ⟨_,.own node slot,.data⟩

theorem Own.preserve (entry : Own h i k v w e c) (obj : Object) :
    Own (h.allocate obj).2 i k v w e c := by
  obtain ⟨o,node,slot⟩ := entry
  exact ⟨o,Heap.allocate_preserves node obj,slot⟩

structure Wrote (h : Heap S) (i : ObjectId) (k : Key) (v : V) (e c : Bool)
    (t : Heap S) : Prop where
  write : ∀ call, Set call h i k v (.object i) 1 (.normal true,t)
  value : Own t i k v true e c
  other : ∀ j, j ≠ i → t.node j = h.node j
  frame : ∀ q x w a b, q ≠ k → Own h i q x w a b → Own t i q x w a b

theorem Own.store (before : Own h i k old true e c) (v : V) :
    ∃ t, Wrote h i k v e c t := by
  obtain ⟨o,node,slot⟩ := before
  let u := o.put k (.data v true e c)
  let t := h.setNode i u
  have final : t.node i = some u := Heap.node_setNode node u
  refine ⟨t,fun _ => ⟨_,.own node slot,.data (.replace node slot)⟩,
    ⟨u,final,Object.own_put _ _ _⟩,fun _ ne => Heap.node_setNode_other _ ne _,?_⟩
  rintro q x w a b ne ⟨obj,seen,other⟩
  cases Option.some.inj (node.symm.trans seen)
  exact ⟨u,final,(Object.own_put_other _ ne _).trans other⟩

theorem Wrote.result (ok : Wrote h i k v e c t) (strict : Bool) (call : Calls S) :
    ∃ status, Set call h i k v (.object i) 1 status ∧
      GlobalPrimitive.finish strict v status = (.normal v,t) :=
  ⟨_,ok.write call,by cases strict <;> rfl⟩

def finalize (original : Objects.Completion V) (last : Outcome S V) : Outcome S V :=
  match last with
  | (.normal _,s) => (original,s)
  | (.typeError,s) => (.typeError,s)
  | (.throwValue err,s) => (.throwValue err,s)

theorem cleanup (prior : Objects.Completion V) (v : V) (t : Heap S) :
    finalize prior (.normal v,t) = (prior,t) ∧
    finalize prior (.typeError,t) = (.typeError,t) ∧
    finalize prior (.throwValue v,t) = (.throwValue v,t) := ⟨rfl,rfl,rfl⟩

structure Restored (h : Heap S) (i : ObjectId) (target backup : Key)
    (old rhs : V) (t : Heap S) : Prop where
  trace : ∃ saved middle,
    Wrote h i backup old true false saved ∧
    Wrote saved i target rhs false true middle ∧
    Own middle i backup old true true false ∧
    Own middle i target rhs true false true ∧
    Wrote middle i target old false true t
  binding : Own t i target old true false true
  copy : Own t i backup old true true false
  completion : finalize (.normal rhs) (.normal old,t) = (.normal rhs,t)

theorem restore (source : Own h i k old true false true)
    (declared : Own h i q .undef true true false) (ne : k ≠ q) (rhs : V) :
    ∃ t, Restored h i k q old rhs t := by
  obtain ⟨saved,save⟩ := declared.store old
  obtain ⟨middle,changed⟩ := (save.frame _ _ _ _ _ ne source).store rhs
  have copied := changed.frame _ _ _ _ _ (Ne.symm ne) save.value
  obtain ⟨t,restored⟩ := changed.value.store old
  exact ⟨t,⟨saved,middle,save,changed,copied,changed.value,restored⟩,restored.value,
    restored.frame _ _ _ _ _ (Ne.symm ne) copied,rfl⟩

end JsProof.Test262.GlobalIdentity
