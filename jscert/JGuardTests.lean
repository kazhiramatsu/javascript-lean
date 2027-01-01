import JExecutionIntro
import JTIntro
import ObjectArrayLength
import ObjectArrayCreate
import ObjectApplyArguments

/-! Local controls on the old rules and their execution guards. These
intermediate requests need not occur in all well-formed programs. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096
set_option Elab.async false

namespace JsProof.JSCert.Typed.Execution.GuardTests
open Concrete Values Objects

private theorem different {a b : T} (h : (a == b) = false) : a ≠ b :=
  fun eq => Bool.false_ne_true (h.symm.trans ((T.beq_iff _ _).mpr eq))

theorem apply_disequality_allows_object :
    loc 0 ≠ nullV ∧ loc 0 ≠ undef ∧ loc 0 ≠ loc 1 ∧ Guard.badArgArray (loc 0) = false :=
  ⟨nofun, nofun, different rfl, rfl⟩

theorem array_disequality_allows_number :
    num .posZero ≠ num (.ofNat 1) ∧ Guard.singleItem (num .posZero) = false :=
  ⟨different rfl, rfl⟩

theorem object_create :
    Guard.prototype (loc 0) = some true ∧ Guard.prototype nullV = some true ∧
    Guard.prototype undef = some false ∧ Guard.prototype (flag true) = some false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem branch_controls :
    Guard.singleItem nullV = true ∧ Guard.singleItem (loc 0) = true ∧
    Guard.singleItem (units [48]) = true ∧ Guard.badArgArray (units []) = true ∧
    Guard.badArgArray nullV = false ∧ Guard.badArgArray undef = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem faults (s : String) :
    Guard.prototype (.fault s) = none ∧ Guard.singleItem (.fault s) = false ∧
    Guard.badArgArray (.fault s) = false ∧ Guard.lengthMatch (.z 0) (.fault s) = none ∧
    Guard.changesKind (.fault s) (.fields {}) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem length_controls :
    num (Number.ofInt 0) ≠ num .negZero ∧
    Guard.lengthMatch (.z 0) (num .negZero) = some true ∧
    Guard.lengthMatch (.z 0) (num .posZero) = some true ∧
    Guard.lengthMatch (.z 0) (num .nan) = some false ∧
    Guard.lengthMatch (.z 0) (num (.ofNat 4294967296)) = some false ∧
    Guard.lengthMatch (.z 4294967295) (num (.ofNat 4294967295)) = some true ∧
    Guard.lengthMatch (.z 4294967296) (num (.ofNat 4294967296)) = none :=
  ⟨different rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The previous rule compared "is data" alone. The Test262 descriptor
operation preserves a data property's value under an enumerable update. -/
theorem generic_update (v : Objects.Value) :
    let a := Descriptor.data v true false true
    let d : Properties.Fields := {enumerable := some true}
    (Properties.Fields.full a).data ≠ d.data ∧
    Guard.changesKind (.attr a) (.fields d) = false ∧
    d.merge a = .data v true true true ∧
    Guard.changesKind (.attr a) (.fields {getter := some none}) = true :=
  ⟨nofun, rfl, rfl, rfl⟩

def empty : E .t_prog := F.prog_intro_2 F.false_0 F.nil_0
def inst (l : E .t_env_loc) (b : E .t_bool) := F.spec_binding_inst_8_3 empty b l

theorem no_vars : F.prog_vardecl_1 empty = F.nil_0 := by
  apply Subtype.ext
  change op {} "prog_vardecl" [empty.val] = _
  have raw : empty.val = T.node "prog_intro" [no,nilV] := by
    change op {} "prog_intro" [no,nilV] = _
    simp only [op,no,nilV,flag,atom,T.ok,List.all_cons,List.all_nil,Bool.and_true] <;> rfl
  rw [raw]
  have accepted : (T.node "prog_intro" [no,nilV]).ok = true := by
    simp [T.ok,no,flag,nilV,atom]
  simp only [op,accepted,List.all_cons,List.all_nil,Bool.and_true]
  change ls (collectVars (.node "prog_intro" [no,nilV])) = nilV
  simp [collectVars,no,flag,nilV,atom,ls]

/-- The old rule permits an independently quantified heap, even for
an empty declaration list. No assumption about the subderivation. -/
theorem old_binding (cfg : Input) (s t : E .t_state) (c : E .t_execution_ctx)
    (l : E .t_env_loc) (b : E .t_bool) :
    Typed.Derives cfg (.expr s c (inst l b) (F.out_void_1 t)) := by
  apply Typed.Derives.red_spec_binding_inst_8 s l t
  rw [no_vars]
  exact Typed.Derives.red_spec_binding_inst_var_decls_nil ..

def stop : E .t_res := F.res_break_1 (F.label_string_1 F.lit1)
def switchStep (s : E .t_state) :=
  F.stat_switch_nodefault_6_3 F.resvalue_empty_0 (F.out_ter_2 s stop) F.nil_0

theorem stop_raw : stop.val = result "break" emptyRV (.node "label_string" [units []]) := by
  change op {} "res_break" [op {} "label_string" [units []]] = _
  have raw : op {} "label_string" [units []] = T.node "label_string" [units []] := by
    simp only [op,units,T.ok,List.all_cons,List.all_nil,Bool.and_true] <;> rfl
  rw [raw]
  simp only [op,units,T.ok,List.all_cons,List.all_nil,Bool.and_true] <;> rfl

theorem stop_type : F.res_type_1 stop = F.restype_break_0 := by
  apply Subtype.ext
  change op {} "res_type" [stop.val] = _
  rw [stop_raw]
  simp only [op,result,asVal,emptyRV,atom,units,T.ok,List.all_cons,List.all_nil,Bool.and_true] <;> rfl

theorem normal_excludes_break : F.res_type_1 stop ≠ F.restype_normal_0 := by
  rw [stop_type]
  intro eq
  have := congrArg (fun x => x.val.tag) eq
  change ("restype_break" : String) = "restype_normal" at this
  contradiction

theorem old_switch_ignores_break (cfg : Input) (s : E .t_state) (c : E .t_execution_ctx) :
    Typed.Derives cfg (.stat s c (switchStep s) (F.out_ter_2 s F.resvalue_empty_0)) := by
  apply Typed.Derives.red_stat_switch_nodefault_6_normal s s c stop _ F.resvalue_empty_0
  · have e : F.res_value_1 stop = F.resvalue_empty_0 := by
      apply Subtype.ext
      change op {} "res_value" [stop.val] = _
      rw [stop_raw]
      simp only [op,result,asVal,emptyRV,atom,units,T.ok,List.all_cons,List.all_nil,Bool.and_true] <;> rfl
    rw [e]
    unfold choose
    split <;> rfl
  · exact Typed.Derives.red_stat_switch_nodefault_5_nil ..

/-- For every possible Uint32, the successful match is exactly the
length accepted by the Array constructor model used in Test262. -/
theorem lengths_agree {n : Nat} (small : n ≤ Arrays.maxLength) (x : Number) :
    Guard.lengthMatch (.z (.ofNat n)) (num x) = some true ↔
      Arrays.asLength x = some n := by
  have range : 0 ≤ Int.ofNat n ∧ Int.ofNat n ≤ 4294967295 :=
    ⟨Int.natCast_nonneg n, Int.ofNat_le.mpr small⟩
  rw [Guard.lengthMatch_iff, and_iff_right range]
  change (Number.ofNat n).strictEqual x = true ↔ _
  constructor
  · intro ok
    suffices Arrays.asLength (Number.ofNat n) = Arrays.asLength x from
      this.symm.trans (Arrays.asLength_natural small)
    rcases (Number.strictEqual_iff _ _).mp ok with ⟨_,_,eq | ⟨a,b⟩ | ⟨a,b⟩⟩
    · exact congrArg Arrays.asLength eq
    · rw [a,b]; rfl
    · rw [a,b]; rfl
  · intro accepted
    obtain ⟨_,sign,mag,good⟩ := (Arrays.asLength_iff _ _).mp accepted
    have hx := Number.natural_exact (Nat.le_trans small (by decide : Arrays.maxLength ≤ 2^53))
    rw [Number.strictEqual_iff_le, Number.finite_le_iff hx mag, Number.finite_le_iff mag hx]
    rcases good with rfl | rfl
    · exact ⟨Int.le_refl _,Int.le_refl _⟩
    · cases sign <;> exact ⟨Int.le_refl _,Int.le_refl _⟩

theorem converted_index {x : Number} {n : Nat} (ok : Arrays.asLength x = some n) :
    truncated x % 4294967296 = Int.ofNat n := by
  obtain ⟨small,sign,mag,good⟩ := (Arrays.asLength_iff _ _).mp ok
  rw [truncated,mag]
  change (if sign then -Int.ofNat (n*2^1074 / 2^1074) else Int.ofNat (n*2^1074 / 2^1074))
    % 4294967296 = _
  rw [Nat.mul_div_cancel _ (by decide : 0 < 2^1074)]
  rcases good with rfl | rfl
  · exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Nat.lt_succ_of_le small))
  · cases sign <;> rfl

/-- For a single numeric argument there is exactly one value being
converted. The constructor chooses the same success/rejection case for
every binary64 representation as the independent Array model. For a
length *update*, two effectful conversions can yield different values. -/
theorem converted_guard (x : Number) :
    Guard.lengthMatch (.z (truncated x % 4294967296)) (num x) = some (Arrays.asLength x).isSome := by
  cases observed : Arrays.asLength x with
  | some n =>
    rw [converted_index observed]
    exact (lengths_agree ((Arrays.asLength_iff _ _).mp observed).1 x).mpr observed
  | none =>
    have pos : (0 : Int) < 4294967296 := by decide
    have lo := Int.emod_nonneg (truncated x) (Int.ne_of_gt pos)
    have hi := Int.emod_lt_of_pos (truncated x) pos
    have small : (truncated x % 4294967296).toNat ≤ Arrays.maxLength :=
      Nat.le_of_lt_succ ((Int.toNat_lt lo).mpr hi)
    rw [← Int.toNat_of_nonneg lo]
    generalize (truncated x % 4294967296).toNat = n at *
    have eq : Guard.lengthMatch (.z (.ofNat n)) (num x) ≠ some true := by
      intro hit
      rw [(lengths_agree small x).mp hit] at observed
      contradiction
    have range : 0 ≤ Int.ofNat n ∧ Int.ofNat n ≤ 4294967295 :=
      ⟨Int.natCast_nonneg n, Int.ofNat_le.mpr small⟩
    change Guard.lengthMatch (.z (.ofNat n)) (num x) = some false
    simp only [Guard.lengthMatch,num,ite_eq_left range] at eq ⊢
    cases flag : (Number.ofInt (.ofNat n)).strictEqual x
    · rfl
    · exact False.elim (eq (congrArg some flag))

theorem single_item_agrees (proto : Option ObjectId) (v : Objects.Value)
    (h : Guard.singleItem (.val v) = true) :
    Arrays.Constructs proto [v] (some (Arrays.build proto 1 [some v])) := by
  refine Arrays.Constructs.items (vs := [v]) ?_ (by decide : 1 ≤ Arrays.maxLength)
  rintro ⟨x,eq⟩
  cases eq
  exact Guard.singleItem_not_number _ h x rfl

theorem numeric_length_agrees (proto : Option ObjectId) (x : Number)
    {n : Nat} (small : n ≤ Arrays.maxLength)
    (h : Guard.lengthMatch (.z (.ofNat n)) (num x) = some true) :
    Arrays.Constructs proto [.primitive (.number x)] (some (Arrays.build proto n [])) :=
  .length ((lengths_agree small x).mp h)

open Objects.FunctionDispatch in
theorem bad_list_agrees {S : Type} (ops : ArraySearch.Ops S) (limit : Nat)
    (enabled : Heap S → ObjectId → Bool) (call : Invoke S)
    (h : Heap S) (id : ObjectId) (arg list : Objects.Value)
    (bad : Guard.badArgArray (.val list) = true) :
    Effects.applyWith .function enabled ops limit call h (.object id) arg list =
      some (.typeError,h) := by
  rcases (Guard.badArgArray_iff _).mp bad with ⟨b,e⟩ | ⟨u,e⟩ | ⟨n,e⟩ <;>
    cases e <;> cases on : enabled h id <;> simp only [Effects.applyWith, run, on] <;> rfl

theorem binding (cfg : Input) (s : E .t_state) (c : E .t_execution_ctx)
    (l : E .t_env_loc) (b : E .t_bool) :
    Execution.Derives cfg (.expr s c (inst l b) (F.out_void_1 s)) := by
  apply Execution.Derives.red_spec_binding_inst_8
  rw [no_vars]
  exact Execution.Derives.red_spec_binding_inst_var_decls_nil ..

theorem abrupt_guards : holds (F.abrupt_res_1 stop) ∧
    F.res_type_1 stop ≠ F.restype_throw_0 ∧
    stop = F.res_overwrite_value_if_empty_2 F.resvalue_empty_0 stop := by
  refine ⟨?_,?_,?_⟩
  · change op {} "abrupt_res" [stop.val] = _
    rw [stop_raw]
    simp only [op,result,asVal,emptyRV,atom,units,T.ok,List.all_cons,List.all_nil,Bool.and_true] <;> rfl
  · rw [stop_type]
    intro eq
    have := congrArg (fun x => x.val.tag) eq
    change ("restype_break" : String) = "restype_throw" at this
    contradiction
  · apply Subtype.ext
    change stop.val = op {} "res_overwrite_value_if_empty" [emptyRV,stop.val]
    rw [stop_raw]
    simp only [op,result,asVal,emptyRV,atom,units,T.ok,List.all_cons,List.all_nil,Bool.and_true] <;> rfl

theorem normal_raw : (F.res_normal_1 F.resvalue_empty_0).val = result "normal" := by
  change op {} "res_normal" [emptyRV] = _
  simp only [op,emptyRV,atom,T.ok,List.all_cons,List.all_nil,Bool.and_true] <;> rfl

theorem old_switch_two_answers (cfg : Input) (s : E .t_state) (c : E .t_execution_ctx)
    (ok : s.val.ok = true) :
    Typed.Derives cfg (.stat s c (switchStep s) (F.out_ter_2 s F.resvalue_empty_0)) ∧
    Typed.Derives cfg (.stat s c (switchStep s) (F.out_ter_2 s stop)) ∧
    F.out_ter_2 s F.resvalue_empty_0 ≠ F.out_ter_2 s stop := by
  obtain ⟨a,b,d⟩ := abrupt_guards
  refine ⟨old_switch_ignores_break cfg s c,
    Typed.Derives.red_stat_switch_nodefault_6_abrupt s s c stop stop _ _ a b d,?_⟩
  have eq (r : E .t_res) (h : r.val.ok = true) :
      (F.out_ter_2 s r).val = T.node "out_ter" [s.val,normal r.val] := by
    change op {} "out_ter" [s.val,r.val] = _
    simp only [op,ok,h,List.all_cons,List.all_nil,Bool.and_true] <;> rfl
  have left : (F.res_normal_1 F.resvalue_empty_0).val.ok = true := by
    rw [normal_raw]
    simp [T.ok,result,atom,emptyRV,emptyLab,asVal]
  have right : stop.val.ok = true := by
    rw [stop_raw]
    simp [T.ok,result,atom,emptyRV,units,asVal]
  intro same
  have distinct := congrArg (fun v => v.val) same
  change (F.out_ter_2 s (F.res_normal_1 F.resvalue_empty_0)).val = _ at distinct
  rw [eq _ left,eq _ right,normal_raw,stop_raw] at distinct
  have tags := congrArg (fun v => ((v.atN 1).atN 0).tag) distinct
  change ("restype_normal" : String) = "restype_break" at tags
  contradiction

theorem switch_preserves_break (cfg : Input) (s : E .t_state) (c : E .t_execution_ctx) :
    Execution.Derives cfg (.stat s c (switchStep s) (F.out_ter_2 s stop)) := by
  obtain ⟨a,b,d⟩ := abrupt_guards
  exact Execution.Derives.red_stat_switch_nodefault_6_abrupt s s c stop stop _ _ a b d

theorem switch_preserves_normal (cfg : Input) (s : E .t_state) (c : E .t_execution_ctx) :
    Execution.Derives cfg (.stat s c
      (F.stat_switch_nodefault_6_3 F.resvalue_empty_0
        (F.out_ter_2 s F.resvalue_empty_0) F.nil_0) (F.out_ter_2 s F.resvalue_empty_0)) := by
  apply Execution.Derives.red_stat_switch_nodefault_6_normal s s c
    (F.res_normal_1 F.resvalue_empty_0) _ F.resvalue_empty_0
  · apply Subtype.ext
    change op {} "res_type" [(F.res_normal_1 F.resvalue_empty_0).val] = _
    rw [normal_raw]
    simp only [op,result,asVal,emptyRV,emptyLab,atom,T.ok,List.all_cons,List.all_nil,Bool.and_true] <;> rfl
  · have e : F.res_value_1 (F.res_normal_1 F.resvalue_empty_0) = F.resvalue_empty_0 := by
      apply Subtype.ext
      change op {} "res_value" [(F.res_normal_1 F.resvalue_empty_0).val] = _
      rw [normal_raw]
      simp only [op,result,asVal,emptyRV,emptyLab,atom,T.ok,List.all_cons,List.all_nil,Bool.and_true] <;> rfl
    rw [e]
    unfold choose
    split <;> rfl
  · exact Execution.Derives.red_stat_switch_nodefault_5_nil ..

/-- A zero length still performs ToString(separator). The original
continuation may start in t instead of s, even for the default comma. -/
theorem old_join (cfg : Input) (s t : E .t_state) (c : E .t_execution_ctx)
    (l : E .t_object_loc) :
    Typed.Derives cfg (.expr s c (F.spec_call_array_proto_join_3_3 l F.sym44 F.undef_0)
      (F.out_ter_2 t F.lit1)) := by
  apply Typed.Derives.red_spec_call_array_proto_join_3_undef s t c l F.sym44 _
    (F.out_ter_2 t (F.convert_prim_to_string_1 (F.prim_string_1 F.lit2))) _ rfl
  · exact Typed.Derives.red_spec_to_string_prim t c (F.prim_string_1 F.lit2) _ rfl
  · exact Typed.Derives.red_spec_call_array_proto_join_4 _ _ _ _ _ _ rfl

theorem join_default (cfg : Input) (s : E .t_state) (c : E .t_execution_ctx)
    (l : E .t_object_loc) :
    Execution.Derives cfg (.expr s c (F.spec_call_array_proto_join_3_3 l F.sym44 F.undef_0)
      (F.out_ter_2 s F.lit1)) := by
  apply Execution.Derives.red_spec_call_array_proto_join_3_undef s c l F.sym44 _
    (F.out_ter_2 s (F.convert_prim_to_string_1 (F.prim_string_1 F.lit2))) _ rfl
  · exact Execution.Derives.red_spec_to_string_prim s c (F.prim_string_1 F.lit2) _ rfl
  · exact Execution.Derives.red_spec_call_array_proto_join_4 _ _ _ _ _ _ rfl

theorem join_separator (cfg : Input) (s : E .t_state) (c : E .t_execution_ctx)
    (l : E .t_object_loc) (v : E .t_prim)
    (defined : F.value_prim_1 v ≠ F.value_prim_1 F.undef_0) :
    Execution.Derives cfg (.expr s c (F.spec_call_array_proto_join_3_3 l F.sym44 v)
      (F.out_ter_2 s F.lit1)) := by
  apply Execution.Derives.red_spec_call_array_proto_join_3_other s c l F.sym44 _
    (F.out_ter_2 s (F.convert_prim_to_string_1 v)) _ defined
  · exact Execution.Derives.red_spec_to_string_prim s c v _ rfl
  · exact Execution.Derives.red_spec_call_array_proto_join_4 _ _ _ _ _ _ rfl

/-- The integer guard added at step 3g distinguishes all three cases,
including redefining a non-writable length to its present value. -/
theorem shrink_guard (u v : E .t_int) (a b : Int)
    (left : u.val = .z a) (right : v.val = .z b) :
    holds (F.sym48 u v) ↔ a < b := by
  change op {} "<" [u.val,v.val] = yes ↔ _
  rw [left,right]
  have cmp : op {} "<" [.z a,.z b] = flag (a < b) := by
    simp only [op,T.ok,List.all_cons,List.all_nil,Bool.and_true] <;> rfl
  rw [cmp]
  simp [flag,yes]

theorem shrink_controls :
    holds (F.sym48 F.sym44 F.sym45) ∧
    ¬ holds (F.sym48 F.sym45 F.sym45) ∧
    ¬ holds (F.sym48 F.sym45 F.sym44) :=
  ⟨(shrink_guard _ _ 0 1 rfl rfl).mpr (by decide),
   fun h => (Int.lt_irrefl 1) ((shrink_guard _ _ 1 1 rfl rfl).mp h),
   fun h => (by decide : ¬ (1 : Int) < 0) ((shrink_guard _ _ 1 0 rfl rfl).mp h)⟩

/-- A fault in type_of is also unequal to both tags in the original
Object.create rejection branch. It is not a primitive prototype. -/
theorem rejected_fault (err : String) :
    op {} "type_of" [.fault err] ≠ atom "type_object" ∧
    op {} "type_of" [.fault err] ≠ atom "type_null" ∧
    Guard.prototype (.fault err) = none := by
  have e : op {} "type_of" [.fault err] = .fault "type_of" := by
    simp [op,T.ok]
  rw [e]
  exact ⟨nofun,nofun,rfl⟩

/-- Minimal heap observations at the strict function caller guard.
A clean reference can still be absent from the heap. -/
def sampleCode (strict : Bool) :=
  T.node "funcbody_intro" [.node "prog_intro" [flag strict,nilV],units []]

def sampleState (strict : Bool) :=
  let props := ls [pair (atom "object_code_") (present (sampleCode strict))]
  let obj := T.node "object" [.obj {},text "Function",props]
  T.node "state" [ls [pair (loc 1) obj],nilV,.z 2]

theorem caller_controls :
    heapOps "spec_function_get_error_case" [sampleState true,text "caller",loc 1] = some yes ∧
    heapOps "spec_function_get_error_case" [sampleState false,text "caller",loc 1] = some no ∧
    heapOps "spec_function_get_error_case" [sampleState true,text "name",loc 1] = some no ∧
    heapOps "spec_function_get_error_case" [sampleState true,text "caller",nullV] = some no :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem caller_hidden_lookup :
    (loc 2).ok = true ∧
    getObj (sampleState true) (loc 2) = .fault "dangling" ∧
    slot (getObj (sampleState true) (loc 2)) "object_code_" = .fault "missing object" ∧
    heapOps "spec_function_get_error_case" [sampleState true,text "caller",loc 2] = some no := by
  exact ⟨by simp [loc,T.ok],rfl,rfl,rfl⟩

end JsProof.JSCert.Typed.Execution.GuardTests

#print axioms JsProof.JSCert.Typed.Execution.Guard.prototype_iff
#print axioms JsProof.JSCert.Typed.Execution.Guard.badArgArray_iff
#print axioms JsProof.JSCert.Typed.Execution.Guard.singleItem_not_number
#print axioms JsProof.JSCert.Typed.Execution.Guard.lengthMatch_iff
#print axioms JsProof.JSCert.Typed.Execution.Guard.generic_preserves_kind
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.apply_disequality_allows_object
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.array_disequality_allows_number
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.object_create
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.branch_controls
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.faults
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.length_controls
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.generic_update
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.no_vars
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.old_binding
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.stop_raw
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.stop_type
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.normal_excludes_break
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.old_switch_ignores_break
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.lengths_agree
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.converted_index
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.converted_guard
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.single_item_agrees
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.numeric_length_agrees
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.bad_list_agrees
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.binding
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.abrupt_guards
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.normal_raw
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.old_switch_two_answers
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.switch_preserves_break
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.switch_preserves_normal
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.old_join
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.join_default
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.join_separator
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.shrink_guard
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.shrink_controls
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.rejected_fault
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.caller_controls
#print axioms JsProof.JSCert.Typed.Execution.GuardTests.caller_hidden_lookup
