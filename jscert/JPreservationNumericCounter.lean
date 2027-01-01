import JPreservationNumericGlobal
import JPreservationArithmeticExamples
import JPreservationLocalDeclLaws
import JPreservationSeriesLiteral

/-!
Initialize a numeric counter and perform compound assignment using a
fresh lookup in the updated environment. Both declarative environment
records and ordinary object environment records instantiate Access.
-/
namespace JsProof.JSCert.Typed.Invariant.Numeric
open Concrete Total Total.Heap Window Control Values
open Script.Global (Expression quiet quiet_normal)
open Local (Response Query)
open JsProof.JSCert.Source
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
  {s t l v w a b c : T} {x y z : Number}

open Local (Evaluation Target Write)
open Catch (quad four_ok)
variable {start mid post : St} {k : Opcode}

open Local (Cell Resolution reference)
variable {key : E .t_string} {addr : T} {strict free : Bool}
  {holdsAt : St → T → Prop} {frame : St → St → Prop}

open Script.Series (expr expr_source expr_typed)
open Objects.Compound (Binary)

def literal (x : Number) := expr (.node "literal_number" [num x])
def declare (key : T) (x : Number) :=
  T.node "stat_var_decl" [Local.initializedList key (literal x)]
def change (key : T) (k : Opcode) (y : Number) :=
  compound (Local.identifier key) k (literal y)

theorem literal_ok (x : Number) : Source .t_expr (literal x) :=
  expr_source (.number x)

theorem declare_ok (named : Name v) (x : Number) : Source .t_stat (declare v x) :=
  .node rfl (.group30 .stat_var_decl_1) r968
    (.args (.cons (.pair (.text named) (.some (literal_ok x))) .nil) .noArgs)

theorem change_ok (named : Name v) (k : Opcode) (y : Number) : Source .t_expr (change v k y) :=
  compound_source (Local.identifier_source named) (literal_ok y)

theorem Access.initialize (h : Access cfg cx key strict addr holdsAt frame)
    (bridge : Projects (Execution.Derives cfg)) (old : holdsAt st v) (x : Number) :
    ∃ next, Effect cfg st.val cx.val (declare key.val x) next.val (result "normal" emptyRV) ∧
      frame st next ∧ holdsAt next (num x) := by
  have l := h.resolve old
  have rhs : Evaluation cfg st cx (literal x) st (num x) :=
    Local.evaluated l.place.state l.context bridge (.literal (.number x))
  obtain ⟨next,put,keep,written⟩ := h.replace old x
  have init := l.initializer rhs put
  have code := (Local.single_decl init).statement
  have nil : (F.nil_0 : Local.Items).val = nilV := compute_eq (xs := []) r321 rfl rfl
  rw [Local.item_cons init.syntaxOK (tail := F.nil_0) (by rw [nil]; exact .nil),
    Local.initialized_eq (name := l.place.key) (p := rhs.expr) l.place.name rhs.source,nil] at code
  exact ⟨next,code,keep,written⟩

theorem Access.update {b : Binary} (h : Access cfg cx key strict addr holdsAt frame)
    (bridge : Projects (Execution.Derives cfg)) (seen : holdsAt st (num x))
    (opCode : MathCode k b) (equation : Test262.Compound.ArithmeticNumber.run x y b = some z) :
    ∃ next, Evaluation cfg st cx (change key.val k y) next (num z) ∧
      frame st next ∧ holdsAt next (num z) := by
  have l := h.resolve seen
  have rhs : Evaluation cfg st cx (literal y) st (num y) :=
    Local.evaluated l.place.state l.context bridge (.literal (.number y))
  obtain ⟨next,put,keep,written⟩ := h.replace seen z
  exact ⟨next,(h.loaded seen).numeric rhs opCode equation put bridge,keep,written⟩

end JsProof.JSCert.Typed.Invariant.Numeric
