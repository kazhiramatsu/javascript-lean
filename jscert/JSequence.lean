import JOpenIntro
import JTryExecution

/-! Source-order composition via the actual ES5 continuations. -/
namespace JsProof.JSCert.Typed.Execution
open Concrete
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option Elab.async false

variable {cfg : Input} {p : Needs} {s t u : State} {c : Context}
  {prev : E .t_resvalue} {r : E .t_res} {code finalizer : Stmt}
  {prior : E (.seq .t_stat)} {elements : E (.seq .t_element)} {strict : E .t_bool}

def snoc (xs : E (.seq .t_stat)) (stmt : Stmt) := F.sym41 xs (F.sym47 stmt F.nil_0)

/-- Execute a statement after any normally completed block. A throw
preserves its own value. The other completions can inherit an empty slot. -/
theorem Open.sequence
    (first : Open cfg p (.stat s c (F.stat_block_1 prior) (F.out_ter_2 t prev)))
    (next : Open cfg p (.stat t c code (F.out_ter_2 u r))) :
    Open cfg p (.stat s c (F.stat_block_1 (snoc prior code))
      (F.out_ter_2 u (choose (F.res_type_1 r = F.restype_throw_0)
        r (F.res_overwrite_value_if_empty_2 prev r)))) := by
  apply Open.red_stat_block_cons s c _ _ _ _ first
  apply Open.red_stat_block_1 s t c _ _ _ _ next
  by_cases h : F.res_type_1 r = F.restype_throw_0
  · simp only [choose,h,↓reduceIte]
    exact .red_stat_block_2_throw _ _ _ _ _ h
  · simp only [choose,h,↓reduceIte]
    exact .red_stat_block_2_not_throw _ _ _ _ _ _ h rfl

/-- The next program element runs in the prior's final store. -/
theorem Open.programStatement
    (first : Open cfg p (.prog s c (F.prog_intro_2 strict elements) (F.out_ter_2 t prev)))
    (next : Open cfg p (.stat t c code (F.out_ter_2 u r))) :
    Open cfg p (.prog s c (F.prog_intro_2 strict (F.sym38 elements (F.element_stat_1 code)))
      (F.out_ter_2 u (F.res_overwrite_value_if_empty_2 prev r))) := by
  apply Open.red_prog_cons s c _ _ _ _ _ first
  apply Open.red_prog_1_stat s t c _ _ _ _ next
  exact .red_prog_2 _ _ _ _ _ _ rfl

/-- A normally completing finally changes the store but retains the body
completion, including a throw, return, break or continue. -/
theorem Open.normalFinally
    (body : Open cfg p (.stat s c code (F.out_ter_2 t r)))
    (last : Open cfg p (.stat t c finalizer (F.out_ter_2 u prev))) :
    Open cfg p (.stat s c (F.stat_try_3 code F.None_0 (F.Some_1 finalizer))
      (F.out_ter_2 u r)) := by
  have clean := Open.red_stat_try_4_finally t c r finalizer _ _ last
    (Open.red_stat_try_5_finally_result t u c r prev)
  apply Open.red_stat_try s c _ _ _ _ _ body
  by_cases h : F.res_type_1 r = F.restype_throw_0
  · exact .red_stat_try_1_throw_no_catch s t c r _ _ h clean
  · exact .red_stat_try_1_no_throw s t c r _ _ _ h clean

theorem Open.literal (cfg : Input) (s : State) (c : Context) (l : E .t_literal) :
    Open cfg p (.stat s c (literalStmt l) (finish s (literalValue l))) := by
  let v := literalValue l
  let o := finish s v
  let e := F.expr_literal_1 l
  let reply := F.ret_2 s v
  have eval := Open.red_expr_literal (cfg := cfg) (need := p) s c l v rfl
  have read := Open.red_spec_ref_get_value_value (cfg := cfg) (need := p) s c v
  have next := Open.red_spec_expr_get_value_1 s s c v reply read
  have expr := Open.red_spec_expr_get_value s c e o reply eval next
  exact Open.red_stat_expr s c e o reply expr (Open.red_stat_expr_1 s s c v)

/-- A real open proof can be compiled before the body is supplied. -/
theorem wrapThrow (cfg : Input) (s : State) (c : Context) (b : Bool)
    (body : Stmt) (t : State) (result : E .t_res) :
    Open cfg (fun x => x = .stat s c body (F.out_ter_2 t result))
      (.stat s c (F.stat_try_3 body F.None_0 (F.Some_1 (literalStmt (boolLiteral b))))
        (F.out_ter_2 t result)) :=
  Open.normalFinally (s := s) (t := t) (r := result)
    (prev := F.resvalue_value_1 (literalValue (boolLiteral b))) (.hole rfl)
    (Open.literal _ _ _ _)

/-- The hole consumes the independently proved, nested throwing try. Its
normal outer cleanup cannot change the exception into a boolean return. -/
theorem nestedCleanup (cfg : Input) (s : State) (c : Context) (ok : s.val.ok = true) (b : Bool) :
    Derives cfg (.stat s c
      (F.stat_try_3 ReferenceTry.program F.None_0 (F.Some_1 (literalStmt (boolLiteral b))))
      (ReferenceTry.out s false)) := by
  apply (wrapThrow cfg s c b ReferenceTry.program s (ReferenceTry.raised false)).discharge
  rintro _ rfl
  exact throwsFalse cfg s c ok

end JsProof.JSCert.Typed.Execution
