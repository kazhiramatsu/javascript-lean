import JSiteFaultLayout

/-!
An accessor continuation whose incoming normal value is true. This
configuration satisfies At, but is not asserted to be the return of
CreateFunction or to arise from evaluating a complete program.
-/
namespace JsProof.JSCert.Typed.FaultCollision
open Concrete Total Total.Heap Invariant ReferenceCases
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option backward.match.sparseCases false
set_option Elab.async false

def base : E .t_object_loc := F.prealloc_throw_type_error_0
def prop := CallerSite.key
def rest : E (.seq (.pair .t_propname .t_propbody)) := F.nil_0

def badGet : E .t_descriptor :=
  F.descriptor_intro_6 F.None_0 F.None_0 (F.Some_1 truthValue) F.None_0
    (F.Some_1 F.true_0) (F.Some_1 F.true_0)

def badSet : E .t_descriptor :=
  F.descriptor_intro_6 F.None_0 F.None_0 F.None_0 (F.Some_1 truthValue)
    (F.Some_1 F.true_0) (F.Some_1 F.true_0)

def get (s : State) := F.expr_object_3_get_4 base prop (answer s true) rest
def set (s : State) := F.expr_object_3_set_4 base prop (answer s true) rest
def pointer (i : Nat) : E .t_object_loc := ⟨loc i,.objectId i⟩
def leak (s : State) (i : Nat) := finish s (F.value_object_1 (pointer i))

theorem invalid : badGet.val = .fault "descriptor_intro" ∧
    badSet.val = .fault "descriptor_intro" := by
  have truth : truthValue.val = yes := flagValue true
  have yesOk : yes.ok = true := by simp [yes,flag,T.ok]
  have someVal : (F.Some_1 truthValue).val = present yes := by
    change op {} "Some" [truthValue.val] = _
    rw [truth]
    exact node_eq (xs:=[yes]) r70 (by simp [yesOk])
  have trueVal : (F.Some_1 F.true_0).val = present yes := by
    change op {} "Some" [yes] = _
    exact node_eq (xs:=[yes]) r70 (by simp [yesOk])
  have rt := r160
  unfold route at rt
  constructor
  · change op {} "descriptor_intro" [(@F.None_0 .t_value).val, (@F.None_0 .t_bool).val,
      (F.Some_1 truthValue).val, (@F.None_0 .t_value).val, (F.Some_1 F.true_0).val, (F.Some_1 F.true_0).val] = _
    rw [Site.noneVal,Site.noneVal,someVal,trueVal]
    simp only [op,present,absent,atom,T.ok,yesOk,List.all_cons,List.all_nil,Bool.and_true,
      List.length_cons,List.length_nil,rt]
    <;> rfl
  · change op {} "descriptor_intro" [(@F.None_0 .t_value).val, (@F.None_0 .t_bool).val,
      (@F.None_0 .t_value).val, (F.Some_1 truthValue).val, (F.Some_1 F.true_0).val, (F.Some_1 F.true_0).val] = _
    rw [Site.noneVal,Site.noneVal,someVal,trueVal]
    simp only [op,present,absent,atom,T.ok,yesOk,List.all_cons,List.all_nil,Bool.and_true,
      List.length_cons,List.length_nil,rt]
    <;> rfl

theorem rawLeak {s : State} (hs : StateOK s.val) (i : Nat) :
    (leak s i).val = .node "out_ter" [s.val,result "normal" (loc i)] := by
  apply rawFinish s hs.clean _ (.object i)
  change op {} "value_object" [loc i] = _
  exact compute_eq r1015 (by simp [loc,T.ok]) rfl

theorem rawReturn {s : State} (hs : StateOK s.val) :
    Code s.val .t_out (answer s true).val := by
  rw [answerResult s hs.clean]
  exact .out (.terminated hs (.normal (.value (.primitive (.boolean true)))))
    (.inr ⟨fun _ h => h,fun _ h => h,fun _ h => h⟩)

theorem input {s : State} {c : Typed.Context} (hs : StateOK s.val)
    (hc : Invariant.Context s.val c.val) :
    Invariant.At s.val c.val .t_ext_expr (get s).val ∧
    Invariant.At s.val c.val .t_ext_expr (set s).val := by
  have live : Code s.val .t_object_loc base.val := .object (i:=73) (hs.builtin (by decide))
  have name : Code s.val .t_string prop.val := .source (.text CallerSite.callerKey)
  have term := rawReturn hs
  have tail : Code s.val (.seq (.pair .t_propname .t_propbody)) rest.val := .nil
  have ok : [base.val,prop.val,(answer s true).val,rest.val].all T.ok = true := by
    simp [live.clean hs,name.clean hs,term.clean hs,tail.clean hs]
  constructor
  · apply entered hs hc
    have h := node_eq (xs:=[base.val,prop.val,(answer s true).val,rest.val]) (k:="expr_object_3_get") r265 ok
    change (get s).val = _ at h
    rw [h]
    exact .node (.group12 .expr_object_3_get_4) r265
      (.args live (.args name (.args term (.args tail .noArgs))))
  · apply entered hs hc
    have h := node_eq (xs:=[base.val,prop.val,(answer s true).val,rest.val]) (k:="expr_object_3_set") r266 ok
    change (set s).val = _ at h
    rw [h]
    exact .node (.group12 .expr_object_3_set_4) r266
      (.args live (.args name (.args term (.args tail .noArgs))))

structure Inspect (s : State) : Prop where
  clean : s.val.ok = true
  getter : holds (F.object_method_4 F.object_get_own_prop__0 s base F.builtin_get_own_prop_default_0)
  define : holds (F.object_method_4 F.object_define_own_prop__0 s base F.builtin_define_own_prop_default_0)
  absent : holds (F.object_property_4 s base prop F.None_0)
  sealed : holds (F.object_extensible_3 s base F.false_0)

set_option backward.match.sparseCases true in
theorem probe_eq (s l : T) (u : List Nat) (x : T) :
    heapOps "object_property" [s,l,units u,x] =
      (match (getObj s l).atN 0 with
       | .obj o => some (flag (opt T.attr (o.own (.string u)) == x))
       | _ => some no) := by rfl

theorem inspect : Inspect F.state_initial_0 := by
  have hs := initial_typed_state.clean
  have clean : base.val.ok = true := by simp [base,thrower_identity,loc,T.ok]
  obtain ⟨m,repr,g,d⟩ := layout
  constructor
  · exact hs
  · change op {} "object_method" [F.object_get_own_prop__0.val,F.state_initial_0.val,
      base.val,F.builtin_get_own_prop_default_0.val] = yes
    apply compute_eq r349
    · simp [hs,clean,total_object_get_own_prop__0.2,total_builtin_get_own_prop_default_0.2]
    · rw [state_projection]
      change some (flag (slot (getObj initial (loc 73)) "object_get_own_prop_" ==
        atom "builtin_get_own_prop_default")) = some yes
      rw [repr]
      change some (flag (getKey m (atom "object_get_own_prop_") (atom "builtin_get_own_prop_default") ==
        atom "builtin_get_own_prop_default")) = some yes
      rw [getKey_missing g,(T.beq_iff _ _).mpr rfl]
      rfl
  · change op {} "object_method" [F.object_define_own_prop__0.val,F.state_initial_0.val,
      base.val,F.builtin_define_own_prop_default_0.val] = yes
    apply compute_eq r349
    · simp [hs,clean,total_object_define_own_prop__0.2,total_builtin_define_own_prop_default_0.2]
    · rw [state_projection]
      change some (flag (slot (getObj initial (loc 73)) "object_define_own_prop_" ==
        atom "builtin_define_own_prop_default")) = some yes
      rw [repr]
      change some (flag (getKey m (atom "object_define_own_prop_") (atom "builtin_define_own_prop_default") ==
        atom "builtin_define_own_prop_default")) = some yes
      rw [getKey_missing d,(T.beq_iff _ _).mpr rfl]
      rfl
  · change op {} "object_property" [F.state_initial_0.val,base.val,prop.val,(@F.None_0 .t_attributes).val] = yes
    apply compute_eq r356
    · simp [hs,clean,prop,CallerSite.callerKey.clean,(@total_None_0 .t_attributes).2]
    · rw [state_projection]
      have hl : base.val = loc 73 := rfl
      have hp : prop.val = units [99,97,108,108,101,114] := rfl
      rw [hl,hp,Site.noneVal]
      rw [compute,probe_eq,repr]
      change some (flag (absent == absent)) = some yes
      rw [(T.beq_iff _ _).mpr rfl]
      rfl
  · change op {} "object_extensible" [F.state_initial_0.val,base.val,F.false_0.val] = yes
    apply compute_eq r337
    · simp [hs,clean,total_false_0.2]
    · rw [state_projection]
      change some (flag (slot (getObj initial (loc 73)) "object_extensible_" == no)) = some yes
      rw [repr]
      rfl

end JsProof.JSCert.Typed.FaultCollision
