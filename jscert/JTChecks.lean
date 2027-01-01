import JTIntro
namespace JsProof.JSCert.Typed
open Concrete
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

abbrev State := E .t_state
abbrev Context := E .t_execution_ctx
abbrev Expr := E .t_expr
abbrev Stmt := E .t_stat
abbrev Program := E .t_prog
abbrev Outcome := E .t_out
abbrev Request (r : Ty) := E (.request r)
abbrev Reply (r : Ty) := E (.reply r)

def boolLiteral (b : Bool) : E .t_literal :=
  ⟨.node "literal_bool" [flag b],.astBool b⟩

def numberLiteral (n : Values.Number) : E .t_literal :=
  ⟨.node "literal_number" [num n],.astNumber (.number n)⟩

def literalValue (l : E .t_literal) : E .t_value := F.value_prim_1 (F.convert_literal_to_prim_1 l)
def literalStmt (l : E .t_literal) : Stmt := F.stat_expr_1 (F.expr_literal_1 l)
def finish (s : State) (v : E .t_value) : Outcome := F.out_ter_2 s v

theorem literalStatement (cfg : Input) (s : State) (c : Context) (l : E .t_literal) :
    Derives cfg (.stat s c (literalStmt l) (finish s (literalValue l))) := by
  let v := literalValue l
  let o := finish s v
  let e := F.expr_literal_1 l
  let reply := F.ret_2 s v
  have eval := Derives.red_expr_literal (cfg := cfg) s c l v rfl
  have read := Derives.red_spec_ref_get_value_value (cfg := cfg) s c v
  have next := Derives.red_spec_expr_get_value_1 s s c v reply read
  have expr := Derives.red_spec_expr_get_value s c e o reply eval next
  exact Derives.red_stat_expr s c e o reply expr (Derives.red_stat_expr_1 s s c v)

theorem emptyProgram (cfg : Input) (s : State) (c : Context) (b : E .t_bool) :
    Derives cfg (.prog s c (F.prog_intro_2 b F.nil_0) (F.out_ter_2 s F.resvalue_empty_0)) :=
  Derives.red_prog_nil s c b

def defined : Judgment → Bool
  | .javascript p o => p.val.ok && o.val.ok
  | .expr s c e o => s.val.ok && c.val.ok && e.val.ok && o.val.ok
  | .stat s c e o => s.val.ok && c.val.ok && e.val.ok && o.val.ok
  | .prog s c e o => s.val.ok && c.val.ok && e.val.ok && o.val.ok
  | .spec s c e o => s.val.ok && c.val.ok && e.val.ok && o.val.ok

inductive Checked (cfg : Input) : Judgment → Prop where
  | infer : defined g = true → Applies cfg g xs → (∀ x ∈ xs, Checked cfg x) → Checked cfg g

theorem Checked.forget {cfg : Input} {g : Judgment} (h : Checked cfg g) : Derives cfg g := by
  induction h with
  | infer _ r _ ih => exact .infer r ih

theorem Checked.definedGoal {cfg : Input} {g : Judgment} (h : Checked cfg g) : defined g = true := by
  cases h with
  | infer ok _ _ => exact ok

theorem typedInduction {cfg : Input} {P : Judgment → Prop}
    (closed : ∀ {g xs}, Applies cfg g xs → (∀ x ∈ xs, P x) → P g)
    {g : Judgment} (d : Derives cfg g) : P g := by
  induction d with
  | infer r _ ih => exact closed r ih

section
variable (s : State) (c : Context) (l : E .t_literal) (e : Expr) (t : Stmt)
variable (v : E .t_value) (o : Outcome) (d : E .t_descriptor)
#check_failure F.expr_literal_1 t
#check_failure F.stat_expr_1 s
#check_failure Judgment.expr c s e o
#check_failure Judgment.prog s c e o
#check_failure Judgment.stat s c t v
#check_failure Judgment.spec s c (F.spec_to_int32_1 v) (F.ret_2 s d)
#check_failure Judgment.spec s c (F.spec_to_descriptor_1 v) (F.ret_2 s v)
#check_failure F.stat_block_1 (show E (.seq .t_expr) from F.sym47 e F.nil_0)
#check_failure F.expr_assign_3 e (F.Some_1 l) e
#check_failure F.object_set_property_5 s v F.undef_0 d s
end

#eval show IO Unit from do
  let s := F.state_initial_0
  let c := F.execution_ctx_initial_1 F.false_0
  let v := literalValue (boolLiteral true)
  let o := finish s v
  let cases := [
    v.val == yes, (literalValue (numberLiteral .negZero)).val == num .negZero,
    o.val == .node "out_ter" [initial,result "normal" yes],
    defined (.stat s c (literalStmt (boolLiteral true)) o),
    (F.spec_to_int32_1 v).val == .node "spec_to_int32" [yes],
    (F.ret_2 s v).val == .node "specret_val" [initial,yes],
    (F.descriptor_intro_empty_0.val == T.fields {}),
    (F.prog_intro_2 F.false_0 F.nil_0).val == program no []]
  unless cases.all id do throw (IO.userError (reprStr cases))
  IO.println s!"typed checks {cases.length}"
#print axioms literalStatement
#print axioms emptyProgram
#print axioms typedInduction
#print axioms Checked.forget
#print axioms Checked.definedGoal
end JsProof.JSCert.Typed
