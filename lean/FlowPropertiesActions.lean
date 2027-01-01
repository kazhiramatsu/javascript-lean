import FlowObjectAccept
import Test262Properties

/-! Heap operations used by verifyProperty. Resolve a descriptor on the
    actual holder. Require a normal result before each continuation.
    An absent holder differs from a holder with an absent key. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false

namespace JsProof.Test262.PropertyComposition
open JsProof.Objects Properties
open Flow.ObjectEffect (lift normal inspect require normal_iff inspect_iff require_iff)
open Flow (Runs)

structure Invocation where
  statement : Statement
  holder : ObjectId
  fn : ObjectId

abbrev Code (S : Type) := Flow.Plan (Heap S) Invocation Unit Unit

variable {S : Type} {sys : Flow.System (Heap S) Invocation Unit}
  {call : Calls S} {h t u : Heap S} {i : ObjectId} {k : Key}
  {old trial : Objects.Value} {w : Bool} {o : Object}

def seq (first next : Code S) : Code S := first.bind fun _ => next

theorem seq_iff {first next : Code S} :
    Runs sys (seq first next) h () t ↔
      ∃ u, Runs sys first h () u ∧ Runs sys next u () t := by
  rw [seq, Runs.bind_iff]
  exact ⟨fun ⟨⟨⟩,_,a,b⟩ => ⟨_,a,b⟩, fun ⟨_,a,b⟩ => ⟨(),_,a,b⟩⟩

def descriptor (i : ObjectId) (k : Key) (old : Objects.Value) (w : Bool) : Code S :=
  inspect fun h =>
    match (h.node i).bind (fun o => o.own k) with
    | some (.data x a false true) => same x old && decide (a = w)
    | _ => false

theorem descriptor_iff :
    Runs sys (descriptor i k old w) h () t ↔
      (∃ o, h.node i = some o ∧ o.own k = some (.data old w false true)) ∧ h = t := by
  rw [descriptor,inspect_iff]
  refine and_congr_left fun _ => ?_
  constructor
  · intro ok
    cases node : h.node i with
    | none => rw [node] at ok; cases ok
    | some o =>
      refine ⟨o,rfl,?_⟩
      rw [node,Option.bind_some] at ok
      split at ok
      · next x a eq =>
          obtain ⟨value,attr⟩ := Bool.and_eq_true_iff.mp ok
          rw [eq,(same_iff x old).mp value,of_decide_eq_true attr]
      · cases ok
  · rintro ⟨o,node,own⟩
    rw [node,Option.bind_some,own]
    exact Bool.and_eq_true_iff.mpr ⟨(same_iff _ _).mpr rfl,decide_eq_true rfl⟩

def missing (i : ObjectId) (k : Key) : Code S :=
  inspect fun h => (h.node i).any fun o => (o.own k).isNone

theorem missing_iff :
    Runs sys (missing i k) h () t ↔
      (∃ o, h.node i = some o ∧ o.own k = none) ∧ h = t := by
  rw [missing,inspect_iff]
  refine and_congr_left fun _ => ?_
  constructor
  · intro ok
    cases node : h.node i with
    | none => rw [node] at ok; cases ok
    | some o =>
      rw [node] at ok
      exact ⟨o,rfl,Option.isNone_iff_eq_none.mp ok⟩
  · rintro ⟨o,node,own⟩
    rw [node]
    exact Option.isNone_iff_eq_none.mpr own

def observe (call : Calls S) (i : ObjectId) (k : Key)
    (expected : Objects.Value) (positive : Bool) : Code S :=
  normal (lift (fun h => get call h i k (.object i) 1)) fun seen =>
    require (decide (same seen expected = positive))

theorem observe_iff :
    Runs sys (observe call i k trial w) h () t ↔
      ∃ seen, Get call h i k (.object i) 1 (.normal seen,t) ∧ same seen trial = w := by
  rw [observe,normal_iff]
  constructor
  · rintro ⟨seen,u,read,eq⟩
    obtain ⟨ok,rfl⟩ := require_iff.mp eq
    exact ⟨seen,get_iff.mpr (Runs.action_iff.mp read),of_decide_eq_true ok⟩
  · rintro ⟨seen,read,ok⟩
    exact ⟨seen,t,Runs.action_iff.mpr (get_iff.mp read),
      require_iff.mpr ⟨decide_eq_true ok,rfl⟩⟩

def assign (call : Calls S) (i : ObjectId) (k : Key)
    (v : Objects.Value) (accepted : Bool) : Code S :=
  normal (lift (fun h => set call h i k v (.object i) 1)) fun result =>
    require (decide (result = accepted))

theorem assign_iff :
    Runs sys (assign call i k trial w) h () t ↔
      Objects.Set call h i k trial (.object i) 1 (.normal w,t) := by
  rw [assign,normal_iff]
  constructor
  · rintro ⟨result,u,put,eq⟩
    obtain ⟨ok,rfl⟩ := require_iff.mp eq
    cases of_decide_eq_true ok
    exact set_iff.mpr (Runs.action_iff.mp put)
  · intro put
    exact ⟨w,t,Runs.action_iff.mpr (set_iff.mp put),require_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def remove (i : ObjectId) (k : Key) : Code S :=
  normal (lift (fun h => Properties.delete h i k)) require

theorem remove_iff :
    Runs sys (remove i k) h () t ↔ Properties.delete h i k = some (.normal true,t) := by
  rw [remove,normal_iff]
  constructor
  · rintro ⟨result,u,act,eq⟩
    obtain ⟨rfl,rfl⟩ := require_iff.mp eq
    exact Runs.action_iff.mp act
  · intro done
    exact ⟨true,t,Runs.action_iff.mpr done,require_iff.mpr ⟨rfl,rfl⟩⟩

end JsProof.Test262.PropertyComposition

#print axioms JsProof.Test262.PropertyComposition.seq_iff
#print axioms JsProof.Test262.PropertyComposition.descriptor_iff
#print axioms JsProof.Test262.PropertyComposition.missing_iff
#print axioms JsProof.Test262.PropertyComposition.observe_iff
#print axioms JsProof.Test262.PropertyComposition.assign_iff
#print axioms JsProof.Test262.PropertyComposition.remove_iff
