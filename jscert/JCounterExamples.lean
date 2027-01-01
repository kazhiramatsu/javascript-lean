import JAccessorSite
import JProofSyntaxOps
import JExecutionIntro

/-!
Concrete countermodels for the reference judgments. Every Checked leaf
has a clean input *and* output. These statements concern the named
intermediate operations, independently of a front end's reachability.
-/
namespace JsProof.JSCert.Typed.ReferenceCases
open Concrete Total
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000

def initCtx := F.execution_ctx_initial_1 F.false_0

theorem initCtx_ok : initCtx.val.ok = true :=
  (total_execution_ctx_initial_1 _ total_false_0.2).2

/-- A returned primitive retains both its payload and the store. -/
theorem rawFinish (s : State) (hs : s.val.ok = true) (v : E .t_value)
    (p : Objects.Value) (hv : v.val = T.val p) :
    (finish s v).val = T.node "out_ter" [s.val,result "normal" (.val p)] := by
  change op {} "out_ter" [s.val,op {} "res_normal" [op {} "resvalue_value" [v.val]]] = _
  rw [hv]
  have a : op {} "resvalue_value" [.val p] = .val p := by
    simp only [op,T.ok,List.all_cons,List.all_nil,Bool.and_true]
    <;> rfl
  have b : op {} "res_normal" [.val p] = result "normal" (.val p) := by
    simp only [op,T.ok,List.all_cons,List.all_nil,Bool.and_true]
    <;> rfl
  have h : (result "normal" (.val p)).ok = true := by
    simp [result,atom,emptyLab,asVal,T.ok]
  rw [a,b]
  simp only [op,hs,h,List.all_cons,List.all_nil,Bool.and_true]
  <;> rfl

def answer (s : State) (b : Bool) := finish s (if b then F.true_0 else F.false_0)

theorem flagValue (b : Bool) :
    (if b then (F.true_0 : E .t_value) else (F.false_0 : E .t_value)).val = flag b := by
  have cast (b : Bool) : op {} "prim_bool" [flag b] = flag b := by
    simp only [op,flag,T.ok,List.all_cons,List.all_nil,Bool.and_true]
    <;> rfl
  have coe (b : Bool) : op {} "value_prim" [op {} "prim_bool" [flag b]] = flag b := by
    rw [cast]
    simp only [op,flag,T.ok,List.all_cons,List.all_nil,Bool.and_true]
    <;> rfl
  cases b
  · exact coe false
  · exact coe true

theorem answerResult (s : State) (hs : s.val.ok = true) (b : Bool) :
    (answer s b).val = T.node "out_ter" [s.val,result "normal" (flag b)] :=
  rawFinish s hs _ _ (flagValue b)

theorem answerOk (s : State) (hs : s.val.ok = true) (b : Bool) :
    (answer s b).val.ok = true := by
  rw [answerResult s hs]
  simp [T.ok,result,hs,atom,emptyLab,flag,asVal]

theorem distinct (s : State) (hs : s.val.ok = true) :
    (answer s true).val ≠ (answer s false).val := by
  rw [answerResult s hs,answerResult s hs]
  intro eq
  cases eq

def arrayTest := F.spec_call_array_is_array_2_3_1 F.lit7

theorem arrayRule (cfg : Input) (s : State) (c : Context)
    (hs : s.val.ok = true) (hc : c.val.ok = true) (b : Bool) :
    Checked cfg (.expr s c arrayTest (answer s b)) := by
  have ok := (total_spec_call_array_is_array_2_3_1 _ total_lit7.2).2
  have clean : defined (.expr s c arrayTest (answer s b)) = true := by
    simp [defined,arrayTest,hs,hc,ok,answerOk s hs]
  cases b
  · exact .infer clean (.useFamily30 (.red_spec_call_array_is_array_3 s c F.lit7)) (by simp)
  · exact .infer clean (.useFamily30 (.red_spec_call_array_is_array_2 s c F.lit7 rfl)) (by simp)

theorem arrayOverlap (cfg : Input) :
    let s := F.state_initial_0
    Checked cfg (.expr s initCtx arrayTest (answer s true)) ∧
    Checked cfg (.expr s initCtx arrayTest (answer s false)) ∧
    (answer s true).val ≠ (answer s false).val :=
  ⟨arrayRule _ _ _ total_state_initial_0.2 initCtx_ok _,
   arrayRule _ _ _ total_state_initial_0.2 initCtx_ok _,distinct _ total_state_initial_0.2⟩

/-- The repaired false branch now requires the negation of the exact
guard of the successful true branch. -/
theorem arrayBranch (cfg : Input) (s : State) (c : Context) :
    Execution.Derives cfg (.expr s c arrayTest (answer s true)) ∧ ¬ (F.lit7 ≠ F.lit7) :=
  ⟨Execution.Derives.red_spec_call_array_is_array_2 s c _ rfl,fun h => h rfl⟩

def booleanCall := F.spec_call_prealloc_3 F.prealloc_bool_proto_to_string_0 truthValue F.nil_0

theorem viewTrue (s : State) (hs : s.val.ok = true) :
    holds (F.value_viewable_as_4 F.lit8 s truthValue F.true_0) := by
  have hv : truthValue.val = yes := flagValue true
  have hw : (F.prim_bool_1 F.true_0).val = yes := by
    change op {} "prim_bool" [yes] = _
    simp only [op,yes,flag,T.ok,List.all_cons,List.all_nil,Bool.and_true]
    <;> rfl
  have hc := total_lit8.2
  have hy : yes.ok = true := by simp [yes,flag,T.ok]
  change op {} "value_viewable_as" [F.lit8.val,s.val,truthValue.val,
    (F.prim_bool_1 F.true_0).val] = yes
  rw [hv,hw]
  simp only [op,hs,hc,hy,List.all_cons,List.all_nil,Bool.and_true]
  <;> rfl

/-- Even an arbitrary clean exception or divergence was possible. -/
theorem booleanArbitrary (cfg : Input) (s : State) (c : Context)
    (hs : s.val.ok = true) (hc : c.val.ok = true) (o : Outcome) (ho : o.val.ok = true) :
    Checked cfg (.expr s c booleanCall o) := by
  have hv := (total_value_prim_1 _ (total_prim_bool_1 _ total_true_0.2).2).2
  have hx : booleanCall.val.ok = true :=
    (total_spec_call_prealloc_3 _ _ _ total_prealloc_bool_proto_to_string_0.2 hv total_nil_0.2).2
  exact .infer (by simp [defined,hs,hc,hx,ho])
    (.useFamily33 (.red_spec_call_bool_proto_to_string_bool s c truthValue F.nil_0 _
      o F.true_0 (viewTrue s hs) rfl)) (by simp)

theorem booleanOverlap (cfg : Input) :
    let s := F.state_initial_0
    Checked cfg (.expr s initCtx booleanCall (answer s true)) ∧
    Checked cfg (.expr s initCtx booleanCall (answer s false)) ∧
    (answer s true).val ≠ (answer s false).val :=
  ⟨booleanArbitrary _ _ _ total_state_initial_0.2 initCtx_ok _ (answerOk _ total_state_initial_0.2 _),
   booleanArbitrary _ _ _ total_state_initial_0.2 initCtx_ok _ (answerOk _ total_state_initial_0.2 _),
   distinct _ total_state_initial_0.2⟩

theorem booleanResult (cfg : Input) (s : State) (c : Context) (hs : s.val.ok = true) :
    ∃ o : Outcome, Execution.Derives cfg (.expr s c booleanCall o) ∧
      o.val = T.node "out_ter" [s.val,result "normal" (text "true")] := by
  refine ⟨_,Execution.Derives.red_spec_call_bool_proto_to_string_bool s c truthValue
    F.nil_0 _ F.true_0 (viewTrue s hs) rfl,?_⟩
  have computed : (F.convert_bool_to_string_1 F.true_0).val = text "true" := by
    change op {} "convert_bool_to_string" [yes] = _
    simp only [op,yes,flag,T.ok,List.all_cons,List.all_nil,Bool.and_true]
    <;> rfl
  have step : op {} "prim_string" [text "true"] = text "true" := by
    simp only [op,text,units,T.ok,List.all_cons,List.all_nil,Bool.and_true]
    <;> rfl
  apply rawFinish s hs
  change op {} "value_prim" [op {} "prim_string" [(F.convert_bool_to_string_1 F.true_0).val]] = _
  rw [computed,step]
  simp only [op,text,units,T.ok,List.all_cons,List.all_nil,Bool.and_true]
  <;> rfl

section
variable {cfg : Input} (s t : State) (c : Context) (v : E .t_value)
  (a b : E .t_object_loc) (k : E .t_string) (ks : E (.seq .t_string))
  (ds : E (.seq (.pair .t_string .t_descriptor))) (d : Reply .t_descriptor) (o : Outcome)

theorem defineArbitrary
    (first : Derives cfg (.spec t c (F.spec_to_descriptor_1 v) d))
    (next : Derives cfg (.expr t c (F.spec_call_object_define_props_5_6 a b k ks ds d) o))
    (other : Outcome) :
    Derives cfg (.expr s c
      (F.spec_call_object_define_props_4_6 (F.out_ter_2 t v) a b k ks ds) other) :=
  .red_spec_call_object_define_props_4 s t c v a b other o k ks ds d first next

theorem defineContinues
    (first : Execution.Derives cfg (.spec t c (F.spec_to_descriptor_1 v) d))
    (next : Execution.Derives cfg (.expr t c (F.spec_call_object_define_props_5_6 a b k ks ds d) o)) :
    Execution.Derives cfg (.expr s c
      (F.spec_call_object_define_props_4_6 (F.out_ter_2 t v) a b k ks ds) o) :=
  .red_spec_call_object_define_props_4 s t c v a b o k ks ds d first next
end

end JsProof.JSCert.Typed.ReferenceCases
