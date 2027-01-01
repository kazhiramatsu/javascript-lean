import JPreservationLocalEvalFresh

/-!
The flag used to choose the environment is the disjunction of body
strictness and (direct call ∧ caller strictness). The binding operation
itself uses the body's strictness, as specified by the original rules.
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

variable {frame : St} {inner : Ctx} {lex : Path} {text : E .t_string}
variable {c : T}
variable {caller hit : Bool} {src : E .t_string} {task : Expression}

structure Entry (cfg : Input) (st : St) (cx : Ctx) (caller : Bool) (p : T)
    (strict : Bool) (lex : Path) (frame : St) (inner : Ctx) (l : T)
    (xs : List T) (hit : Bool) (post : St) : Prop where
  mode : cx.val.atN 3 = flag caller
  layout : Layout st cx (strict || caller) lex frame inner
  plan : Plan cfg frame inner p l xs strict hit post

theorem Entry.reuse (mode : cx.val.atN 3 = no) (context : Context st.val cx.val)
    (plan : Plan cfg st cx p l xs false hit post) :
    Entry cfg st cx false p false (F.execution_ctx_lexical_env_1 cx) st cx l xs hit post :=
  ⟨mode,Layout.reuse plan.install.state context,plan⟩

theorem Installed.entry {h : FreshEval st cx n} (a : Installed cfg h p xs strict post)
    (mode : cx.val.atN 3 = flag caller) (useFresh : (strict || caller) = true) :
    Entry cfg st cx caller p strict (Catch.pushed cx n) h.store (inEval cx n)
      (index n) xs false post :=
  ⟨mode,useFresh.symm ▸ h.layout,a.action⟩

theorem EvalDeclarations.first (a : EvalDeclarations p xs strict) : p.atN 0 = flag strict :=
  (compute_eq (v := p.atN 0) r446 (single_ok a.clean) rfl).symm.trans a.strictness

def evalBody (p text : T) := T.node "funcbody_intro" [p,text]

theorem EvalDeclarations.body (a : EvalDeclarations program.val xs strict) (ok : src.val.ok = true) :
    (F.funcbody_intro_2 program src).val = evalBody program.val src.val :=
  node_eq r290 (both_ok a.clean ok)

theorem EvalDeclarations.body_ok (a : EvalDeclarations p xs strict) (ok : x.ok = true) :
    (evalBody p x).ok = true := by simp [evalBody,T.ok,a.clean,ok]

theorem EvalDeclarations.select (a : EvalDeclarations program.val xs strict) (ok : src.val.ok = true) :
    F.funcbody_prog_1 (F.funcbody_intro_2 program src) = program := by
  apply Subtype.ext
  change op {} _ [(F.funcbody_intro_2 program src).val] = _
  rw [a.body ok]
  exact compute_eq r292 (single_ok (a.body_ok ok)) rfl

theorem directAnd (b : Bool) :
    op {} "&&" [yes,flag b] = flag b := by
  cases b <;> exact compute_eq r39 (both_ok yes_clean (Branch.boolean_clean _)) rfl

theorem flagsOr (x y : Bool) :
    op {} "||" [flag x,flag y] = flag (x || y) := by
  cases x <;> cases y <;>
    exact compute_eq r1019 (both_ok (Branch.boolean_clean _) (Branch.boolean_clean _)) rfl

end JsProof.JSCert.Typed.Invariant.Local
