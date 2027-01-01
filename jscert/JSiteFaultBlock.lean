import JSiteFaultMatch

/-!
The unguarded rule cannot derive these inputs with defined children.
The revised relation disallows them even without checking the children.
Both statements quantify over all final answers.
-/
namespace JsProof.JSCert.Typed.FaultCollision
open Concrete Total Routing
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem disjoint {k : String} {xs : List T}
    (rt : route k xs.length = some (k,xs.length,"node"))
    (other : ¬ AccessorTag k) (bad : Bad (op {} k xs)) : False := by
  obtain ⟨name,_,_,_,_,tag,eq⟩ := bad
  obtain rfl := ((Site.node_iff rt name _).mp eq).1
  exact other tag

theorem badDescriptor {getter} {v} {d : E .t_descriptor}
    (received : v = truthValue)
    (binding : d = accessor getter v)
    {s c a k t o}
    (ok : defined (.expr s c (F.expr_object_4_4 a k d t) o) = true) : False := by
  have x : d.val = .fault "descriptor_intro" := by
    rw [binding,received]
    cases getter
    · exact invalid.2
    · exact invalid.1
  simp only [defined,Bool.and_eq_true] at ok
  have good := ok.1.2
  have args := Site.inputs "expr_object_4" [a.val,k.val,d.val,t.val] good
  have clean := Site.first (Site.rest (Site.rest args))
  rw [x] at clean
  simp [T.ok] at clean

theorem badLocation {v : E .t_value} (received : v = truthValue)
    (location : ∃ i, v.val = loc i) : False := by
  obtain ⟨i,located⟩ := location
  have truth : truthValue.val = yes := ReferenceCases.flagValue true
  rw [received,truth] at located
  cases located

attribute [local irreducible] JsProof.JSCert.Concrete.op

theorem noReference {cfg : Input} {g xs} (r : Family06 cfg g xs)
    (bad : Bad (payload g)) (children : ∀ x ∈ xs, defined x = true) : False := by
  cases r with
  | red_expr_object_3_get v0 v1 v2 v3 v4 v5 v6 v7 v8 bind =>
    have got := fromObject (k:="expr_object_3_get") r265 v4.val v5.val v0 v6 v7.val bad
    exact badDescriptor (getter:=true) got bind (children _ (.head _))
  | red_expr_object_3_set v0 v1 v2 v3 v4 v5 v6 v7 v8 bind =>
    have got := fromObject (k:="expr_object_3_set") r266 v4.val v5.val v0 v6 v7.val bad
    exact badDescriptor (getter:=false) got bind (children _ (.head _))
  | red_expr_array_3_next => exact disjoint (k:="expr_array_3_5") (xs:=[_,_,_]) r208 (by simp [AccessorTag]) bad
  | red_expr_array_add_length => exact disjoint (k:="expr_array_add_length") (xs:=[_,_,_]) r209 (by simp [AccessorTag]) bad
  | red_expr_array_add_length_0 => exact disjoint (k:="expr_array_add_length_0") (xs:=[_,_]) r210 (by simp [AccessorTag]) bad
  | red_expr_array_add_length_1 => exact disjoint (k:="expr_array_add_length_1") (xs:=[_,_,_]) r211 (by simp [AccessorTag]) bad
  | red_expr_array_add_length_2 => exact disjoint (k:="expr_array_add_length_2") (xs:=[_,_,_]) r212 (by simp [AccessorTag]) bad
  | red_expr_array_add_length_3 => exact disjoint (k:="expr_array_add_length_3") (xs:=[_,_]) r213 (by simp [AccessorTag]) bad
  | red_expr_array_add_length_4 => exact disjoint (k:="expr_array_add_length_4") (xs:=[_,_]) r214 (by simp [AccessorTag]) bad
  | red_expr_object => exact disjoint (k:="expr_object") (xs:=[_]) r261 (by simp [AccessorTag]) bad
  | red_expr_object_0 => exact disjoint (k:="expr_object_0") (xs:=[_,_]) r262 (by simp [AccessorTag]) bad
  | red_expr_object_1_nil => exact disjoint (k:="expr_object_1") (xs:=[_,_]) r263 (by simp [AccessorTag]) bad
  | red_expr_object_1_cons => exact disjoint (k:="expr_object_1") (xs:=[_,_]) r263 (by simp [AccessorTag]) bad
  | red_expr_object_2_val => exact disjoint (k:="expr_object_2") (xs:=[_,_,_,_]) r264 (by simp [AccessorTag]) bad
  | red_expr_object_3_val => exact disjoint (k:="expr_object_3_val") (xs:=[_,_,_,_]) r267 (by simp [AccessorTag]) bad
  | red_expr_object_2_get => exact disjoint (k:="expr_object_2") (xs:=[_,_,_,_]) r264 (by simp [AccessorTag]) bad
  | red_expr_object_2_set => exact disjoint (k:="expr_object_2") (xs:=[_,_,_,_]) r264 (by simp [AccessorTag]) bad
  | red_expr_object_4 => exact disjoint (k:="expr_object_4") (xs:=[_,_,_,_]) r268 (by simp [AccessorTag]) bad
  | red_expr_object_5 => exact disjoint (k:="expr_object_5") (xs:=[_,_,_]) r269 (by simp [AccessorTag]) bad
  | red_expr_member => exact disjoint (k:="expr_member") (xs:=[_,_]) r257 (by simp [AccessorTag]) bad
  | red_expr_access => exact disjoint (k:="expr_access") (xs:=[_,_]) r194 (by simp [AccessorTag]) bad
  | red_expr_access_1 => exact disjoint (k:="expr_access_1") (xs:=[_,_]) r195 (by simp [AccessorTag]) bad
  | red_expr_access_2 => exact disjoint (k:="expr_access_2") (xs:=[_,_]) r196 (by simp [AccessorTag]) bad
  | red_expr_access_3 => exact disjoint (k:="expr_access_3") (xs:=[_,_,_]) r197 (by simp [AccessorTag]) bad

theorem noExecution {cfg : Input} {g xs} (r : Execution.Family06 cfg g xs)
    (bad : Bad (payload g)) : False := by
  cases r with
  | red_expr_object_3_get v0 v1 v2 v3 v4 v5 v6 v7 v8 fresh _ =>
    have got := fromObject (k:="expr_object_3_get") r265 v4.val v5.val v0 v6 v7.val bad
    exact badLocation got fresh
  | red_expr_object_3_set v0 v1 v2 v3 v4 v5 v6 v7 v8 fresh _ =>
    have got := fromObject (k:="expr_object_3_set") r266 v4.val v5.val v0 v6 v7.val bad
    exact badLocation got fresh
  | red_expr_array_3_next => exact disjoint (k:="expr_array_3_5") (xs:=[_,_,_]) r208 (by simp [AccessorTag]) bad
  | red_expr_array_add_length => exact disjoint (k:="expr_array_add_length") (xs:=[_,_,_]) r209 (by simp [AccessorTag]) bad
  | red_expr_array_add_length_0 => exact disjoint (k:="expr_array_add_length_0") (xs:=[_,_]) r210 (by simp [AccessorTag]) bad
  | red_expr_array_add_length_1 => exact disjoint (k:="expr_array_add_length_1") (xs:=[_,_,_]) r211 (by simp [AccessorTag]) bad
  | red_expr_array_add_length_2 => exact disjoint (k:="expr_array_add_length_2") (xs:=[_,_,_]) r212 (by simp [AccessorTag]) bad
  | red_expr_array_add_length_3 => exact disjoint (k:="expr_array_add_length_3") (xs:=[_,_]) r213 (by simp [AccessorTag]) bad
  | red_expr_array_add_length_4 => exact disjoint (k:="expr_array_add_length_4") (xs:=[_,_]) r214 (by simp [AccessorTag]) bad
  | red_expr_object => exact disjoint (k:="expr_object") (xs:=[_]) r261 (by simp [AccessorTag]) bad
  | red_expr_object_0 => exact disjoint (k:="expr_object_0") (xs:=[_,_]) r262 (by simp [AccessorTag]) bad
  | red_expr_object_1_nil => exact disjoint (k:="expr_object_1") (xs:=[_,_]) r263 (by simp [AccessorTag]) bad
  | red_expr_object_1_cons => exact disjoint (k:="expr_object_1") (xs:=[_,_]) r263 (by simp [AccessorTag]) bad
  | red_expr_object_2_val => exact disjoint (k:="expr_object_2") (xs:=[_,_,_,_]) r264 (by simp [AccessorTag]) bad
  | red_expr_object_3_val => exact disjoint (k:="expr_object_3_val") (xs:=[_,_,_,_]) r267 (by simp [AccessorTag]) bad
  | red_expr_object_2_get => exact disjoint (k:="expr_object_2") (xs:=[_,_,_,_]) r264 (by simp [AccessorTag]) bad
  | red_expr_object_2_set => exact disjoint (k:="expr_object_2") (xs:=[_,_,_,_]) r264 (by simp [AccessorTag]) bad
  | red_expr_object_4 => exact disjoint (k:="expr_object_4") (xs:=[_,_,_,_]) r268 (by simp [AccessorTag]) bad
  | red_expr_object_5 => exact disjoint (k:="expr_object_5") (xs:=[_,_,_]) r269 (by simp [AccessorTag]) bad
  | red_expr_member => exact disjoint (k:="expr_member") (xs:=[_,_]) r257 (by simp [AccessorTag]) bad
  | red_expr_access => exact disjoint (k:="expr_access") (xs:=[_,_]) r194 (by simp [AccessorTag]) bad
  | red_expr_access_1 => exact disjoint (k:="expr_access_1") (xs:=[_,_]) r195 (by simp [AccessorTag]) bad
  | red_expr_access_2 => exact disjoint (k:="expr_access_2") (xs:=[_,_]) r196 (by simp [AccessorTag]) bad
  | red_expr_access_3 => exact disjoint (k:="expr_access_3") (xs:=[_,_,_]) r197 (by simp [AccessorTag]) bad

theorem rejects {cfg : Input} {g} (bad : Bad (payload g)) :
    ¬ Checked cfg g ∧ ¬ Execution.Derives cfg g := by
  obtain ⟨valid,one⟩ := badRoute bad
  have normal := noBypass bad
  constructor
  · intro checked
    cases checked with
    | infer _ r children =>
      exact noReference (reference_only r valid normal one) bad
        (fun x mem => (children x mem).definedGoal)
  · intro executed
    cases executed with
    | infer r _ => exact noExecution (execution_only r valid normal one) bad

theorem repaired (cfg : Input) (i : Nat) (bound : Heap.capacity ≤ i) :
    let s := F.state_initial_0
    let j (e : E .t_ext_expr) (o : Typed.Outcome) := Judgment.expr s ReferenceCases.initCtx e o
    ∀ e ∈ [get s,set s],
      (let exampleGoal := j e (leak s i)
       Invariant.InputOK exampleGoal ∧ defined exampleGoal = true ∧ Typed.Derives cfg exampleGoal ∧
         ¬ Invariant.OutputOK exampleGoal) ∧
      ∀ o, ¬ Checked cfg (j e o) ∧ ¬ Execution.Derives cfg (j e o) := by
  dsimp only
  intro e mem
  refine ⟨observed cfg i bound e mem,?_⟩
  intro o
  apply rejects
  have h := badInitial Invariant.initial_typed_state
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact h.1
  · exact h.2

end JsProof.JSCert.Typed.FaultCollision
