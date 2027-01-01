import JSiteCaller
import JCounterExamples

/-!
The old read of a primitive is exhibited on a real rule with a checked
initial state, context and return. No inference from a parsed program
into this intermediate rule is assumed or asserted.
-/
namespace JsProof.JSCert.Typed.CallerSite
open Concrete Total Total.Heap Invariant ReferenceCases
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option backward.match.sparseCases false
set_option Elab.async false

def blank : E .t_value := F.value_prim_1 F.undef_0

def key := F.lit21

def receiver : E .t_object_loc := F.prealloc_function_proto_0

def test (s : State) := F.spec_function_get_1_3 receiver key (finish s blank)

theorem finishBlank {s : State} (hs : StateOK s.val) :
    (finish s blank).val = .node "out_ter" [s.val,result "normal" undef] :=
  rawFinish s hs.clean _ .undef Site.undefValue

theorem blankReturn {s : State} (hs : StateOK s.val) :
    Invariant.Outcome (finish s blank).val ∧ Advances s.val (finish s blank).val := by
  rw [finishBlank hs]
  exact ⟨.terminated hs (.normal (.value (.primitive .undef))),
    .inr ⟨fun _ h => h,fun _ h => h,fun _ h => h⟩⟩

theorem callerKey : Name key.val := by
  refine ⟨[99,97,108,108,101,114],rfl,?_,by decide⟩
  intro u h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem enter {s : State} {c : Typed.Context} (hs : StateOK s.val)
    (hc : Invariant.Context s.val c.val) :
    Invariant.At s.val c.val .t_ext_expr (test s).val := by
  obtain ⟨out,later⟩ := blankReturn hs
  have live : Code s.val .t_object_loc receiver.val :=
    .object (i:=16) (hs.builtin (by decide))
  have k : Code s.val .t_string key.val := .source (.text callerKey)
  have raw : (test s).val = .node "spec_function_get_1"
      [receiver.val,key.val,(finish s blank).val] :=
    node_eq (k:="spec_function_get_1") (xs:=[receiver.val,key.val,(finish s blank).val]) r736
      (by simp [live.clean hs,k.clean hs,out.clean])
  apply entered hs hc
  rw [raw]
  exact .node (.group23 .spec_function_get_1_3) r736
    (.args live (.args k (.args (.out out later) .noArgs)))

theorem primitivePath {s : State} (hs : StateOK s.val) :
    getObj s.val blank.val = .fault "dangling" ∧
    slot (getObj s.val blank.val) "object_code_" = .fault "missing object" ∧
    legacy s.val key.val blank.val = no ∧ callerCode s.val blank.val = absent ∧
    (F.spec_function_get_error_case_3 s key blank).val = no := by
  have p : Primitive blank.val := by rw [show blank.val = undef from Site.undefValue]; exact .undef
  have ⟨picked,project,absentCode⟩ := miss (primitive_miss hs p)
  have old : legacy s.val key.val blank.val = no := by
    rw [legacy,project]
    cases (key.val == text "caller") <;> rfl
  have fresh := (typed s key blank hs total_lit21 (safe _ p.clean)).1.trans old
  exact ⟨picked,project,old,absentCode,fresh⟩

theorem intermediate (cfg : Input) {s : State} {c : Typed.Context}
    (hs : StateOK s.val) (hc : Invariant.Context s.val c.val) :
    let j := Judgment.expr s c (test s) (finish s blank)
    InputOK j ∧ Checked cfg j ∧ Execution.Derives cfg j ∧ OutputOK j := by
  have h := enter hs hc
  have out := (blankReturn hs).1
  have neg : ¬ holds (F.spec_function_get_error_case_3 s key blank) := by
    intro yes
    exact (show no ≠ Concrete.yes from nofun) ((primitivePath hs).2.2.2.2.symm.trans yes)
  have defd : defined (.expr s c (test s) (finish s blank)) = true := by
    simp [defined,hs.clean,h.cleanContext,h.cleanCode,out.clean]
  exact ⟨h,.infer defd
    (.useFamily28 (.red_spec_function_get_1_normal s s c receiver key blank neg)) (by simp),
    .infer (.useFamily28 (.red_spec_function_get_1_normal s s c receiver key blank neg))
      (by simp),out.clean,out⟩

theorem initialPath (cfg : Input) :
    let s := F.state_initial_0
    let j := Judgment.expr s initCtx (test s) (finish s blank)
    key.val = text "caller" ∧ blank.val = undef ∧
      getObj s.val blank.val = .fault "dangling" ∧
      slot (getObj s.val blank.val) "object_code_" = .fault "missing object" ∧
      legacy s.val key.val blank.val = no ∧ callerCode s.val blank.val = absent ∧
      (F.spec_function_get_error_case_3 s key blank).val = no ∧
      InputOK j ∧ Checked cfg j ∧ Execution.Derives cfg j ∧ OutputOK j := by
  obtain ⟨g,slot,old,empty,test⟩ := primitivePath initial_typed_state
  exact ⟨rfl,Site.undefValue,g,slot,old,empty,test,
    intermediate cfg initial_typed_state (initial_typed_context (v:=false) rfl)⟩

end JsProof.JSCert.Typed.CallerSite
