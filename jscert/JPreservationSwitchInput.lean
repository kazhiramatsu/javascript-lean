import JPreservationSwitch
import JPreservationCanonical
import JPreservationSequenceForce

/-!
Value selectors use the actual spec_expr_get_value protocol. In the
fragment below evaluating a key preserves the state. Clause bodies
can instead be supplied by any exact block derivation.
-/
namespace JsProof.JSCert.Typed.Invariant.Switch
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {p : Ext} {o u : Out}

structure KeyRead (cfg : Input) (st : St) (cx : Ctx) (e : Key) (x : Val) : Prop where
  clean : e.val.ok = true
  value : Value st.val x.val
  run : Execution.Derives cfg (.spec st cx (F.spec_expr_get_value_1 e) (F.ret_2 st x))
  unique : ∀ {r}, Execution.Derives cfg (.spec st cx (F.spec_expr_get_value_1 e) r) →
    r = F.ret_2 st x

variable {e : Key} {x y : Val} {a : Body} {q : Rows} {m : Saved} {b : Bool}

theorem key_read (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (a : Atom cx.val e.val x.val) :
    KeyRead cfg st cx e x := by
  have result (r : Reply) :
      Execution.Derives cfg (.spec st cx (F.spec_expr_get_value_1 e) r) ↔
      r.val = answer st.val x.val := by
    apply Fetch.characterize_all (st := st) (cx := cx) (.read a) hs hc _ bridge
    exact congrArg (Command.run _ _ _)
      (node_eq (k := "spec_expr_get_value") r724 (single_ok a.source.clean))
  have eq := ret_value (w := x) hs (a.value hc)
  exact ⟨a.source.clean,a.value hc,(result _).mpr eq,
    fun d => Subtype.ext (((result _).mp d).trans eq.symm)⟩

theorem block_exact {xs r} (block : Sequence.Block cfg st.val cx.val xs st.val r)
    (code : a.val = ls xs) (result : o.val = done st.val r) :
    Exact cfg st cx (F.stat_block_1 a) o := by
  have eq := Sequence.block_code code block.syntaxOK
  refine ⟨Runs.typed (by
    change Runs cfg _ _ (F.stat_block_1 a).val o.val
    rw [eq,result]
    exact block.effect.witness),?_⟩
  exact fun d => Subtype.ext ((block.effect.force (Runs.adjust d rfl rfl eq rfl)).trans result.symm)

def bit (b : Bool) := if b then F.true_0 else F.false_0

theorem bit_val (b : Bool) : (bit b).val = flag b := by
  cases b
  · exact compute_eq (k := "false") (xs := []) r286 rfl rfl
  · exact compute_eq (k := "true") (xs := []) r996 rfl rfl

theorem bit_clean (b : Bool) : (bit b).val.ok = true :=
  (bit_val b).symm ▸ Branch.boolean_clean b

theorem bit_distinct (eq : F.true_0 = F.false_0) : False := by
  have bad : flag true = flag false :=
    (bit_val true).symm.trans ((congrArg Subtype.val eq).trans (bit_val false))
  cases bad

theorem strict_test (hx : x.val.ok = true) (hy : y.val.ok = true) :
    F.strict_equality_test_2 x y = bit (strictEq x.val y.val) :=
  Subtype.ext ((compute_eq (k := "strict_equality_test") (xs := [x.val,y.val])
    (v := flag (strictEq x.val y.val))
    r984 (both_ok hx hy) rfl).trans (bit_val _).symm)

theorem ret_clean (hs : StateOK st.val) (hx : Value st.val x.val) :
    (F.ret_2 st x).val.ok = true :=
  (ret_value (w := x) hs hx).symm ▸ (Reply.clean (a := .t_value) (.returned hs (.value hx)))

theorem ret_inj {s : St} (hs : StateOK st.val) (hx : Value st.val x.val)
    (eq : (F.ret_2 s y).val = (F.ret_2 st x).val) : s = st ∧ y = x := by
  obtain ⟨first,second⟩ := read_answer (eq.trans (ret_value hs hx))
  exact ⟨Subtype.ext first,Subtype.ext second⟩

theorem empty_val : F.resvalue_empty_0.val = emptyRV :=
  node_eq (k := "resvalue_empty") (xs := []) r482 rfl

theorem row_clean (he : e.val.ok = true) (ha : a.val.ok = true) (hq : q.val.ok = true) :
    (cons e a q).val.ok = true := by
  obtain ⟨tail,code⟩ := (Stored.typed q.property).1 rfl hq
  have intro : (F.switchclause_intro_2 e a).val = item e a :=
    node_eq r992 (both_ok he ha)
  have row : (item e a).ok = true := by rw [item,T.ok]; exact both_ok he ha
  change (op {} "::" [(F.switchclause_intro_2 e a).val,q.val]).ok = true
  rw [intro,code]
  rw [code] at hq
  rw [compute_eq (v := ls (item e a :: tail)) r47 (both_ok row hq) rfl]
  rw [ls,T.ok] at hq ⊢
  simp only [List.all_cons,row,hq,Bool.and_self]

end JsProof.JSCert.Typed.Invariant.Switch
