import JSiteNegative
import JSiteEntry

/-!
Inspect precisely the stored operands used by negative guards. In a call
continuation, the receiver was saved *before* the argument expressions
ran. Looking it up safely in the resulting heap needs the advancement
condition on the successful reply.
-/
namespace JsProof.JSCert.Typed.Negatives
open Concrete Total Total.Site SiteModel Invariant
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {s t c x v : T} {a : Ty} {k : String} {ts : List Ty} {xs : List T}

theorem codesWidth (h : Codes s ts xs) : xs.length = ts.length := by
  induction h using Codes.rec (motive_1:=fun _ _ _ => True) with
  | noArgs => rfl
  | args _ _ _ ih => simp [ih]
  | _ => trivial

theorem sourceCodes (s : T) (h : Sources ts xs) : Codes s ts xs := by
  induction h using Sources.rec (motive_1:=fun _ _ _ => True) with
  | noArgs => exact .noArgs
  | args x _ _ tail => exact .args (.source x) tail
  | _ => trivial

theorem exprOperands (h : Code s .t_ext_expr (.node k xs))
    (sig : Signature k ts .t_ext_expr) (width : ts.length = xs.length) :
    Codes s ts xs := by
  cases h with
  | source h => cases h with | node invalid _ _ _ => contradiction
  | answer a => cases a
  | expr h =>
    cases h with
    | node _ sig' route args =>
      have stored := sourceCodes s args
      rw [← signature_unique sig' sig .expr .same route
        ((codesWidth stored).symm.trans width.symm)]
      exact stored
  | node sig' route args =>
    rw [← signature_unique sig' sig .same .same route
      ((codesWidth args).symm.trans width.symm)]
    exact args

theorem codeValue (heap : StateOK s) (h : Code s .t_value v) : Invariant.Value s v := by
  obtain ⟨w,rfl⟩ := (code_rep h heap).form
  cases h with
  | source p => cases p
  | answer r => cases r with | value value => exact value

theorem replyState (h : Code s (.reply a) (.node "specret_val" [t,x])) :
    StateOK t ∧ Later s t := by
  cases h with
  | source h => cases h with | node invalid _ _ _ => contradiction
  | answer a => cases a
  | node _ route args =>
    rw [← codesWidth args] at route
    have notNode : Total.route "specret_val" 2 ≠ some ("specret_val",2,"node") := by
      rw [r903]; decide
    exact False.elim (notNode route)
  | reply e later =>
    generalize eq : T.node "specret_val" [t,x] = v at e later
    cases e with
    | returned heap _ =>
      simp only [T.node.injEq,List.cons.injEq] at eq
      rcases eq with ⟨_,rfl,_⟩
      exact ⟨heap,by simpa [ReplyAdvances,T.tag,T.atN,T.args] using later⟩
    | abrupt _ _ => simp at eq

theorem moved (after : Later s t) (valid : Invariant.Value s v) : Invariant.Value t v := by
  cases valid with
  | primitive p => exact .primitive p
  | object live => exact .object (after.object _ live)

theorem readSlot (heap : StateOK s) (valid : Invariant.Value s v) (obj : v.ty = "object")
    (k : String) : (getObj s v).ok = true ∧ (slot (getObj s v) k).ok = true := by
  cases valid with
  | primitive p => cases p <;> simp [T.ty,undef,Objects.Value.undef,nullV,flag,num,units] at obj
  | object live =>
    have record := heap.objects _ ((heap.domain _).mp live)
    exact ⟨live.clean,slotOK live record.slots k⟩

theorem callableSlot (heap : StateOK s) (valid : Invariant.Value s v) :
    (callSlot s v).ok = true := by
  unfold callSlot
  split
  · rename_i h
    exact (readSlot heap valid (beq_iff_eq.mp h) _).2
  · exact goodAtom _

theorem viewSlots (heap : StateOK s) (valid : Invariant.Value s v) (obj : v.ty = "object") :
    (getObj s v).ok = true ∧ (slot (getObj s v) "object_class_").ok = true ∧
      (slot (getObj s v) "object_prim_value_").ok = true :=
  ⟨(readSlot heap valid obj "object_class_").1,(readSlot heap valid obj _).2,(readSlot heap valid obj _).2⟩

theorem callInputs (r : E .t_res) (v : E .t_value) (b : E .t_bool) (t : State)
    (xs : E (.seq .t_value))
    (entered : Invariant.At s c .t_ext_expr (F.expr_call_3_4 r v b (F.ret_2 t xs)).val) :
    StateOK t.val ∧ Invariant.Value t.val v.val ∧ (callSlot t.val v.val).ok = true := by
  have ok := inputs "expr_call_3" [r.val,v.val,b.val,(F.ret_2 t xs).val] entered.cleanCode
  have typed := entered.code
  change Code _ _ (op {} "expr_call_3" [r.val,v.val,b.val,(F.ret_2 t xs).val]) at typed
  rw [node_eq r235 ok] at typed
  have ret : (F.ret_2 t xs).val = .node "specret_val" [t.val,xs.val] :=
    compute_eq (k:="ret") (xs:=[t.val,xs.val]) r486
      (inputs "ret" [t.val,xs.val] (Site.first (rest (rest (rest ok))))) rfl
  rw [ret] at typed
  have args := exprOperands typed (.group11 .expr_call_3_4) rfl
  cases args
  rename_i _ body
  cases body with
  | args value tail =>
    cases tail with
    | args _ tail =>
      cases tail with
      | args reply _ =>
        obtain ⟨ht,adv⟩ := replyState reply
        have movedValue := moved adv (codeValue entered.state value)
        exact ⟨ht,movedValue,callableSlot ht movedValue⟩

theorem preallocInputs (p : E .t_prealloc) (v : E .t_value) (args : E (.seq .t_value))
    (entered : Invariant.At s c .t_ext_expr (F.spec_call_prealloc_3 p v args).val) :
    Invariant.Value s v.val ∧ (v.val.ty = "object" →
      (getObj s v.val).ok = true ∧ (slot (getObj s v.val) "object_class_").ok = true ∧
        (slot (getObj s v.val) "object_prim_value_").ok = true) := by
  have ok := inputs "spec_call_prealloc" [p.val,v.val,args.val] entered.cleanCode
  have typed := entered.code
  change Code _ _ (op {} "spec_call_prealloc" [p.val,v.val,args.val]) at typed
  rw [node_eq r655 ok] at typed
  cases exprOperands typed (.group20 .spec_call_prealloc_3) rfl with
  | args _ tail =>
    cases tail with
    | args value _ =>
      have live := codeValue entered.state value
      exact ⟨live,viewSlots entered.state live⟩

/-- A valid initial heap and a clean typed value are not enough.
A fresh address is unallocated. Its failed call-slot lookup is hidden by
a negative Boolean answer. `callInputs` rules this out for an entered
call continuation. This is an excluded guard instance, not a program. -/
theorem freshLocation :
    ∃ l : E .t_object_loc,
      let s := F.state_initial_0
      let v := F.value_object_1 l
      StateOK s.val ∧ Safe v ∧ ¬ Invariant.Value s.val v.val ∧
      callSlot s.val v.val = .fault "missing object" ∧
      Safe (F.is_callable_2 s v) ∧ (F.is_callable_2 s v).val = no ∧
      ¬ holds (F.is_callable_2 s v) := by
  let l : E .t_object_loc := ⟨loc 65537,.objectId 65537⟩
  let s := F.state_initial_0
  let v := F.value_object_1 l
  have live : StateOK s.val := initial_typed_state
  have eq : v.val = loc 65537 :=
    compute_eq (k:="value_object") (xs:=[loc 65537]) r1015 (by simp [loc,T.ok]) rfl
  have ok : Safe v := safe _ (by rw [eq]; simp [loc,T.ok])
  have hidden : callSlot s.val v.val = .fault "missing object" := by
    rw [eq]
    change slot (getObj initial (loc 65537)) "object_call_" = _
    rw [Heap.initial_fresh.1]
    rfl
  have missing : ¬ Invariant.Value s.val v.val := by
    intro valid
    have h := callableSlot live valid
    rw [hidden] at h
    simp [T.ok] at h
  have test := total_is_callable_2 s v live.clean ok.2
  have noHit : (F.is_callable_2 s v).val = no := by
    change op {} "is_callable" [s.val,v.val] = _
    apply compute_eq r300 (by simp [live.clean,ok.2])
    change some (flag ((callSlot s.val v.val).tag == "Some")) = some no
    rw [hidden]
    rfl
  exact ⟨l,live,ok,missing,hidden,test,noHit,(callable s v test).mpr noHit⟩

/-- If a brand does match, the implicit lift cannot be hiding a
fault. Conversely, negative checks may quantify over a larger type
whose unusable elements are all irrelevant. -/
theorem badBoolean :
    ∃ b : E .t_bool,
      b.val.ok = false ∧
      ∀ (s : State) (v : E .t_value),
        ¬ holds (F.value_viewable_as_4 F.lit8 s v b) := by
  obtain ⟨_,w,_,bad,_⟩ := Arguments.invalidCandidate
  let b := F.convert_value_to_boolean_1 w
  have err : b.val.ok = false := failed "convert_value_to_boolean" bad
  refine ⟨b,err,?_⟩
  intro s v accepted
  have ok : Safe (F.prim_bool_1 b) := viewClean _ _ _ _ accepted
  have noLift := failed "prim_bool" err
  exact Bool.false_ne_true (noLift.symm.trans ok.2)

end JsProof.JSCert.Typed.Negatives
