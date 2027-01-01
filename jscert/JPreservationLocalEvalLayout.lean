import JPreservationLocalEvalLaunch
import JPreservationCatchWitness

/-!
Direct eval (JsPrettyRules.v 2558–2576, JsInterpreter.v 1948–1965,
JsCorrectness.v 3050–3066). Separate entry from execution of the
continuation. Equal pairs cannot be inferred by projection if the
concrete pair constructor itself produced a fault. The selected
reference pair is clean in both the fresh and reused scope cases.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

variable {post next : St} {xs : List T} {bit : Bool}
  {env : E .t_env_loc}
open Script.Global (nil_eq six variables_empty false_bit bit_out)

open Script.Global (arguments spelling atom_clean text_clean functions_empty seven eight)
variable {p : T} {program : E .t_prog} {tail : E (.seq .t_env_loc)}

abbrev Path := E (.seq .t_env_loc)
variable {frame : St} {inner : Ctx} {lex : Path} {text : E .t_string}

structure Layout (st : St) (cx : Ctx) (strict : Bool) (lex : Path)
    (frame : St) (inner : Ctx) : Prop where
  start : StateOK st.val
  caller : Context st.val cx.val
  state : StateOK frame.val
  context : Context frame.val inner.val
  growth : Later st.val frame.val
  valid : lex.val.ok = true
  alloc : F.sym42 lex frame = choose (holds (Branch.bit strict))
    (F.lexical_env_alloc_decl_2 st (F.execution_ctx_lexical_env_1 cx))
    (F.sym42 (F.execution_ctx_lexical_env_1 cx) st)
  select : inner = choose (holds (Branch.bit strict)) (F.execution_ctx_with_lex_same_2 cx lex) cx

theorem Layout.unique {u : St} {c : Ctx} {path : Path} {test : E .t_bool}
    (h : Layout st cx strict lex frame inner) (flagEq : test.val = flag strict)
    (allocated : F.sym42 path u = choose (holds test)
      (F.lexical_env_alloc_decl_2 st (F.execution_ctx_lexical_env_1 cx))
      (F.sym42 (F.execution_ctx_lexical_env_1 cx) st))
    (selected : c = choose (holds test) (F.execution_ctx_with_lex_same_2 cx path) cx) :
    u = frame ∧ c = inner ∧ path = lex := by
  have flagId : test = Branch.bit strict := Subtype.ext flagEq
  subst test
  have seen : op {} "," [path.val,u.val] = pair lex.val frame.val :=
    (congrArg Subtype.val (allocated.trans h.alloc.symm)).trans
      (node_eq r42 (both_ok h.valid h.state.clean))
  obtain ⟨pathEq,uEq⟩ := pair_args (unwrap r42 seen).2
  have same : path = lex := Subtype.ext pathEq
  rw [same] at selected
  exact ⟨Subtype.ext uEq,selected.trans h.select.symm,same⟩

theorem Layout.reuse (start : StateOK st.val) (caller : Context st.val cx.val) :
    Layout st cx false (F.execution_ctx_lexical_env_1 cx) st cx := by
  have skip : ¬holds (Branch.bit false) := by intro h; cases h
  refine ⟨start,caller,start,caller,.refl _,?_,?_,?_⟩
  · change (op {} "execution_ctx_lexical_env" [cx.val]).ok = true
    rw [compute_eq (v := cx.val.atN 0) r188 (single_ok (caller.clean start)) rfl]
    exact (lexical caller).clean start
  · unfold choose
    rw [ite_eq_right skip]
  · unfold choose
    rw [ite_eq_right skip]

theorem arguments_name : Name (units arguments) :=
  ⟨arguments,rfl,by unfold Values.Text.Representable Values.Text.Valid arguments; decide +kernel⟩

structure FreshEval (st : St) (cx : Ctx) (n : Nat) : Prop where
  state : StateOK st.val
  context : Context st.val cx.val
  alloc : Allocation st.val n

/-- Use the same empty-environment allocation as a catch clause.
Neither the catch name nor a catch value is written here. -/
theorem FreshEval.scope (h : FreshEval st cx n) :
    Catch.Ready st.val cx.val (units arguments) Concrete.undef n :=
  ⟨h.state,h.context,h.alloc,arguments_name,.primitive .undef⟩

def FreshEval.store (h : FreshEval st cx n) : St :=
  ⟨_,.second (h.scope.has_scope st.property cx.property)⟩

def inEval (cx : Ctx) (n : Nat) :=
  F.execution_ctx_with_lex_same_2 cx (Catch.pushed cx n)

def evalContext (c : T) (n : Nat) :=
  (c.replaceAt 0 (Catch.chain c n)).replaceAt 1 (Catch.chain c n)

theorem FreshEval.ctx_eq (h : FreshEval st cx n) : (inEval cx n).val = evalContext cx.val n := by
  change op {} _ [cx.val,(Catch.pushed cx n).val] = _
  rw [Catch.pushed_eq h.scope]
  exact compute_eq r193 (both_ok (h.context.clean h.state) (Catch.chain_clean h.state h.context n)) rfl

end JsProof.JSCert.Typed.Invariant.Local
