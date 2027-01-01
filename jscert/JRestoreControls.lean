import JRestoreNative

/-! Non-vacuity and the limits of restoration. The ordinary raw
read rule can return an out-of-range code unit. Even a Has witness
alone need not enforce the semantic ES string invariant. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

def start : Slot "state" := ⟨_,initialState_accept⟩
def startCtx : Slot "execution_ctx" := ⟨_,initialContext_accept⟩

theorem startTyped : Has .t_state start.val := F.state_initial_0.property

theorem startReady : ContextReady startCtx.val := by
  have l : sortOK "lexical_env" rootLex = true := by
    have g : rootLex.ok = true := by simp [rootLex,ls,globalEnv,T.ok]
    simp (disch := decide) only [sortOK,misses,g]
    rfl
  have v : sortOK "value" (loc 21) = true := by
    simp (disch := decide) only [sortOK,misses,(objectPayload 21).1]
    rfl
  have b : sortOK "bool" no = true := by
    simp (disch := decide) only [sortOK,misses,no,bool_ok]
    rfl
  have run : startCtx.val = ctx rootLex rootLex (loc 21) no := by
    change op {} "execution_ctx_initial" [no] = _
    simp only [op,no,bool_ok,List.all_cons,List.all_nil]
    rfl
  have env : Elements .t_env_loc rootLex := by
    intro t h
    have e : t = globalEnv := List.mem_singleton.mp h
    rw [e]
    exact .envId 0
  exact ⟨⟨_,l⟩,⟨_,l⟩,⟨_,v⟩,⟨_,b⟩,run,env,env,fun _ => nofun⟩

def readGoal (cfg : Input) (s : Slot "state") (c : Slot "execution_ctx") (x : Slot "value") :
    Goal T := .spec s.val c.val (op cfg "spec_get_value" [x.val]) (op cfg "ret" [s.val,x.val])

theorem readAllowed (cfg : Input) (s : Slot "state") (c : Slot "execution_ctx")
    (x : Slot "value") : allowed cfg (readGoal cfg s c x) = true := by
  have returned : op {} "ret" [s.val,x.val] = .node "specret_val" [s.val,x.val] := by
    simp only [op,ok s,ok x,List.all_cons,List.all_nil]
    rfl
  simp (disch := decide) only [readGoal,plain,allowed,ok s,ok c,
    unary_node_ok node_spec_get_value (ok x),returned,T.ok,List.all_cons,List.all_nil,
    ok x,Bool.and_true]

theorem oldRead (cfg : Input) (s : Slot "state") (c : Slot "execution_ctx")
    (x : Slot "value") : Concrete.Checked cfg (readGoal cfg s c x) :=
  .infer (readAllowed cfg s c x)
    (.useFamily37 (JSCert.Family37.red_spec_ref_get_value_value (m := model cfg) s c x))
    (fun _ h => False.elim (List.not_mem_nil h))

theorem badUnitSort : sortOK "value" (units [65536]) = true := by
  simp (disch := decide) only [sortOK,misses,(show (units [65536]).ok = true from (payload_literal _).1)]
  rfl

def badUnit : Slot "value" := ⟨_,badUnitSort⟩

theorem badUnitTyped : Has .t_value badUnit.val := by
  let v : Objects.Value := .primitive (.text [65536])
  have e : op {} "attributes_data_value" [.attr (.data v false false false)] = badUnit.val := by
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [← e]
  exact (F.attributes_data_value_1 ⟨_,.data v false false false⟩).property

theorem badUnitRead (cfg : Input) :
    Concrete.Checked cfg (readGoal cfg start startCtx badUnit) ∧ ¬ UTF16 badUnit.val := by
  refine ⟨oldRead _ _ _ _,fun clean => ?_⟩
  have less := clean [65536] rfl 65536 (by simp)
  exact (Nat.lt_irrefl _) less

theorem missingEntry :
    (∀ p : Slot "prog", op {} "parse" [text "x",no,p.val] ≠ yes) ∧
    parseEntry {} (text "x") no ≠ some none ∧ ¬ CoveredParse {} (text "x") no := by
  have tx : sortOK "string" (text "x") = true := by
    simp (disch := decide) only [sortOK,misses,(textPayload "x").1]
    rfl
  have tb : sortOK "bool" no = true := by
    simp (disch := decide) only [sortOK,misses,no,bool_ok]
    rfl
  have read : parseEntry {} (text "x") no = none := by rfl
  refine ⟨?_,by rw [read]; nofun,?_⟩
  · intro p eq
    have h : parseEntry {} (text "x") no = some (some p.val) :=
      (parseIff {} ⟨_,tx⟩ ⟨_,tb⟩ p).mp eq
    rw [read] at h
    contradiction
  · rintro ⟨r,h,_⟩
    rw [read] at h
    contradiction

def polymorphic (t : Ty) : Judgment :=
  .spec (r := t) F.state_initial_0 (F.execution_ctx_initial_1 F.false_0)
    (F.spec_error_spec_1 F.native_error_type_0) (abnormal t ⟨_,.diverge⟩)

/-- A collision of judgment representations. No claim of two
terminating computations is needed or implied here. -/
theorem indexNeeded :
    erase (polymorphic .t_bool) = erase (polymorphic .t_number) ∧
    polymorphic .t_bool ≠ polymorphic .t_number := by
  refine ⟨rfl,fun h => ?_⟩
  have eq : some Ty.t_bool = some Ty.t_number := congrArg index h
  cases Option.some.inj eq

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.startTyped
#print axioms JsProof.JSCert.Restore.startReady
#print axioms JsProof.JSCert.Restore.readAllowed
#print axioms JsProof.JSCert.Restore.oldRead
#print axioms JsProof.JSCert.Restore.badUnitSort
#print axioms JsProof.JSCert.Restore.badUnitTyped
#print axioms JsProof.JSCert.Restore.badUnitRead
#print axioms JsProof.JSCert.Restore.missingEntry
#print axioms JsProof.JSCert.Restore.indexNeeded
