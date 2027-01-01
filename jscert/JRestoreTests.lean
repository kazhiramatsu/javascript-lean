import JRestore
import JRestoreControls

/-! Ordinary and two-stage raw reads. The receiver may be any raw
value in the legacy domain with well-formed strings. The second tree
checks equality of the child and parent reply indices. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

theorem readTree (cfg : Input) (s : Slot "state") (c : Slot "execution_ctx")
    (x : Slot "value") (hs : Has .t_state s.val) (hc : ContextReady c.val) (hx : UTF16 x.val) :
    Tree (database cfg) false true (some .t_value, readGoal cfg s c x) := by
  refine .infer (b := false) (xs := []) ?_ (fun h => h)
    (fun _ => readAllowed cfg s c x) (fun _ h => False.elim (List.not_mem_nil h))
  exact Evidence.page37 (.red_spec_ref_get_value_value s c x hs hc hx)

theorem restoreRead (cfg : Input) (x : Slot "value") (hx : UTF16 x.val) :
    Concrete.Checked cfg (readGoal cfg start startCtx x) ∧
    ∃ j, mark j = (some .t_value, readGoal cfg start startCtx x) ∧ Typed.Checked cfg j :=
  legacyPair (readTree cfg start startCtx x startTyped startReady hx)

theorem replyChecked (cfg : Input) (s : Slot "state") (x : Slot "value")
    (hs : Has .t_state s.val) (hx : UTF16 x.val) :
    sortOK "specret value" (op cfg "ret" [s.val,x.val]) = true ∧
    ReplyReady .t_value (op cfg "ret" [s.val,x.val]) := by
  have p := (boxed x).payload
  have ret : op {} "ret" [s.val,x.val] = .node "specret_val" [s.val,x.val] := by
    simp only [op,ok s,ok x,List.all_cons,List.all_nil]
    rfl
  rw [plain cfg _ (by decide)]
  exact ⟨accepted_reply (s := ⟨_,hs⟩) (v := ⟨_,value x hx⟩) s.property p,
    .inl ⟨_,_,ret,hs,value x hx⟩⟩

theorem returnSlot (x : Slot "value") (hx : UTF16 x.val) :
    sortOK "resvalue" x.val = true ∧ ResultReady x.val := by
  have tag := valueKind x
  have none : x.val.tag ≠ "ref" := by
    obtain ⟨v,e⟩ := boxed x
    rw [e]
    exact (by decide : ("" : String) ≠ "ref")
  refine ⟨?_,hx,fun test => False.elim (none test)⟩
  have h : (x.val.ty != "") = true := by simpa using tag
  simp (disch := decide) only [sortOK,misses,ok x,h,Bool.or_true]
  rfl

def stepGoal (cfg : Input) (s : Slot "state") (c : Slot "execution_ctx") (x : Slot "value") :
    Goal T := .spec s.val c.val
      (op cfg "spec_expr_get_value_1" [op cfg "out_ter" [s.val,x.val]]) (op cfg "ret" [s.val,x.val])

theorem stepAllowed (cfg : Input) (s : Slot "state") (c : Slot "execution_ctx")
    (x : Slot "value") (hs : Has .t_state s.val) (hx : UTF16 x.val) :
    allowed cfg (stepGoal cfg s c x) = true := by
  have p := (boxed x).payload
  have done := accept_ok (accepted_exit (s := ⟨_,hs⟩) (v := ⟨_,value x hx⟩) s.property p)
  change (op {} "out_ter" [s.val,op {} "res_normal" [op {} "resvalue_value" [x.val]]]).ok = true at done
  rw [p.resvalue_value,p.wrap] at done
  have ret := ok (s := "specret value") ⟨_,(replyChecked cfg s x hs hx).1⟩
  change (op cfg "ret" [s.val,x.val]).ok = true at ret
  rw [plain cfg _ (by decide)] at ret
  simp (disch := decide) only [stepGoal,allowed,plain,ok s,ok c,
    unary_node_ok node_spec_expr_get_value_1 done,ret,Bool.and_true]

theorem stepTree (cfg : Input) (s : Slot "state") (c : Slot "execution_ctx")
    (x : Slot "value") (hs : Has .t_state s.val) (hc : ContextReady c.val) (hx : UTF16 x.val) :
    Tree (database cfg) false true (some .t_value,stepGoal cfg s c x) := by
  obtain ⟨rx,rv⟩ := returnSlot x hx
  obtain ⟨rp,good⟩ := replyChecked cfg s x hs hx
  refine .infer (b := false) (xs := [(some .t_value,readGoal cfg s c x)]) ?_
    (fun h => h) (fun _ => stepAllowed cfg s c x hs hx) ?_
  · exact Evidence.page37 (.red_spec_expr_get_value_1 s s c ⟨_,rx⟩ ⟨_,rp⟩ hs hs hc rv good)
  · intro u h
    rw [List.mem_singleton.mp h]
    exact readTree cfg s c x hs hc hx

theorem restoredTwoSteps (cfg : Input) (x : Slot "value") (hx : UTF16 x.val) :
    Concrete.Checked cfg (stepGoal cfg start startCtx x) ∧
    ∃ j, mark j = (some .t_value,stepGoal cfg start startCtx x) ∧ Typed.Checked cfg j :=
  legacyPair (stepTree cfg start startCtx x startTyped startReady hx)

theorem positive (cfg : Input) (b : Bool) :
    let x : Slot "value" := ⟨_,(boolAccepted b).2.1⟩
    ∃ j, mark j = (some .t_value,stepGoal cfg start startCtx x) ∧ Typed.Checked cfg j := by
  let x : Slot "value" := ⟨_,(boolAccepted b).2.1⟩
  apply (restoredTwoSteps cfg x ?_).2
  change UTF16 (literalValue (boolLiteral b)).val
  rw [bool_value]
  exact fun _ => nofun

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.readTree
#print axioms JsProof.JSCert.Restore.restoreRead
#print axioms JsProof.JSCert.Restore.replyChecked
#print axioms JsProof.JSCert.Restore.returnSlot
#print axioms JsProof.JSCert.Restore.stepAllowed
#print axioms JsProof.JSCert.Restore.stepTree
#print axioms JsProof.JSCert.Restore.restoredTwoSteps
#print axioms JsProof.JSCert.Restore.positive
