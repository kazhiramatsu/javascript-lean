import JPreservationBranchPair
import JPreservationBranchTrace

/-!
A guard contract preserves the post-store independently of which arm
is chosen. Both relations implement the atomic instances. The statement
constructors below need only the execution contract.
-/
namespace JsProof.JSCert.Typed.Invariant.Branch
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {s c x v t : T} {b : Bool} {D : Judgment → Prop}

def testInput (p : Expr) := F.spec_expr_get_value_conv_2 F.spec_to_boolean_0 p

theorem atom_iff {st : St} {cx : Ctx} {p : Expr} {r : Receipt}
    (atom : Atom cx.val p.val v) (safe : UniqueRaw v)
    (hs : StateOK st.val) (hc : Context st.val cx.val) (project : Projects D) :
    D (.spec st cx (testInput p) r) ↔ r.val = answer st.val (flag (truth v)) := by
  constructor
  · intro d
    exact forced atom safe hs hc (project.trace d) (request_eq atom.source)
  · intro eq
    obtain ⟨q,w,same,rfl,read⟩ := atom.fetch hs hc
    cases Subtype.ext same
    have ret : r = receipt st (truth w.val) := Subtype.ext (eq.trans (receipt_eq hs _).symm)
    rw [ret]
    exact project.accept (evaluate_pair (atom.value hc) read)

structure Test (cfg : Input) (s c x t : T) (b : Bool) : Prop where
  state : StateOK s
  context : Context s c
  start : Has .t_state s
  env : Has .t_execution_ctx c
  source : Source .t_expr x
  expression : Has .t_expr x
  final : StateOK t
  typed : Has .t_state t
  frame : Later s t
  characterize : ∀ {st : St} {cx : Ctx} {p : Expr} {r : Receipt},
    st.val = s → cx.val = c → p.val = x →
    (Execution.Derives cfg (.spec st cx (testInput p) r) ↔ r.val = answer t (flag b))

theorem atomic {st : St} {cx : Ctx} (a : Atom cx.val x v) (safe : UniqueRaw v)
    (hs : StateOK st.val) (hc : Context st.val cx.val)
    (project : Projects (Execution.Derives cfg)) :
    Test cfg st.val cx.val x st.val (truth v) := by
  obtain ⟨p,_,same,_,_⟩ := a.run hs hc
  refine ⟨hs,hc,st.property,cx.property,a.source,same ▸ p.property,hs,st.property,.refl _,?_⟩
  intro s c q o es ec ex
  cases Subtype.ext es
  cases Subtype.ext ec
  exact atom_iff (v := v) (by rw [ex]; exact a) safe hs hc project

theorem Test.invoke (h : Test cfg s c x t b) {st : St} {cx : Ctx} {p : Expr}
    (es : st.val = s) (ec : cx.val = c) (ex : p.val = x) :
    Execution.Derives cfg (.spec st cx (testInput p) (receipt ⟨t,h.typed⟩ b)) :=
  (h.characterize es ec ex).mpr (receipt_eq h.final b)

theorem Test.preserved (h : Test cfg s c x t b) {st : St} {cx : Ctx} {p : Expr} {r : Receipt}
    (es : st.val = s) (ec : cx.val = c) (ex : p.val = x)
    (d : Execution.Derives cfg (.spec st cx (testInput p) r)) :
    InputOK (.spec st cx (testInput p) r) ∧ OutputOK (.spec st cx (testInput p) r) ∧
      ReplyAdvances s r.val ∧ Context t c := by
  obtain rfl := es
  obtain rfl := ec
  obtain rfl := ex
  have code : Code st.val (.request .t_value) (testInput p).val := by
    rw [testInput,request_eq h.source]
    exact request_code h.source
  refine ⟨entered h.state h.context code,?_,?_,h.context.later h.frame⟩
  · change r.val.ok = true ∧ Reply .t_value r.val
    rw [(h.characterize rfl rfl rfl).mp d]
    exact ⟨answer_flag h.final b,.returned h.final (.value (.primitive (.boolean b)))⟩
  · rw [(h.characterize rfl rfl rfl).mp d]
    exact h.frame

end JsProof.JSCert.Typed.Invariant.Branch
