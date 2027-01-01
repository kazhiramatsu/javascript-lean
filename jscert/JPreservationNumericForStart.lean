import JPreservationNumericIncrement
import JPreservationForInitialize

/-!
A counted loop with a numeric initial value, a strict upper bound and a
prefix increment. Initializing a var in the loop header uses the ordinary
declaration path and performs the same write as an independent var.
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

open Switch (Exact Saved Report Regular Labels)
variable {labs : Labels} {stmt : Stmt} {slot : Saved} {name : Name key.val} {prior : Out}

def initialItems (key : E .t_string) (x : Number) : Local.Items :=
  F.sym47 (F.sym42 key (F.Some_1 (⟨literal x,Script.Series.expr_typed (.number x)⟩ :
    E .t_expr))) F.nil_0

theorem initialItems_eq (named : Name key.val) (x : Number) :
    (initialItems key x).val = Local.initializedList key.val (literal x) := by
  let p : E .t_expr := ⟨literal x,Script.Series.expr_typed (.number x)⟩
  have form := Local.initialized_eq (name := key) (p := p) named (literal_ok x)
  have source : Source Local.itemType (F.sym42 key (F.Some_1 p)).val := by
    rw [form]; exact .pair (.text named) (.some (literal_ok x))
  have nil : (F.nil_0 : Local.Items).val = nilV := compute_eq (xs := []) r321 rfl rfl
  rw [initialItems,Local.item_cons source (tail := F.nil_0) (by rw [nil]; exact .nil),form,nil]
  rfl

theorem Access.install (h : Access cfg cx key strict addr holdsAt frame)
    (bridge : Projects (Execution.Derives cfg)) (old : holdsAt st v) (x : Number) :
    ∃ next, Local.Declarations cfg st cx (initialItems key x) next ∧
      frame st next ∧ holdsAt next (num x) := by
  have l := h.resolve old
  have rhs : Evaluation cfg st cx (literal x) st (num x) :=
    Local.evaluated l.place.state l.context bridge (.literal (.number x))
  obtain ⟨next,put,keep,written⟩ := h.replace old x
  exact ⟨next,Local.single_decl (l.initializer rhs put),keep,written⟩

def condition (named : Name v) (bound : Nat) : Branch.Expr :=
  ⟨comparisonGuard v bound,guard_typed named bound⟩

def stepper (named : Name v) : Branch.Expr :=
  ⟨increment v,increment_typed named⟩

def loopCode (labs : Labels) (key : E .t_string) (named : Name key.val)
    (bound : Nat) (stmt : Stmt) :=
  F.stat_for_var_5 labs (initialItems key (.ofNat 0)) (F.Some_1 (condition named bound))
    (F.Some_1 (stepper named)) stmt

def roundCode (labs : Labels) (slot : Saved) (named : Name v)
    (bound : Nat) (stmt : Stmt) :=
  F.stat_for_2_5 labs slot (F.Some_1 (condition named bound)) (F.Some_1 (stepper named)) stmt

theorem initial_head {bound : Nat}
    (hl : labs.val.ok = true) (hp : stmt.val.ok = true)
    (init : Local.Declarations cfg st cx (initialItems key (.ofNat 0)) mid)
    (rest : Exact cfg mid cx (roundCode labs F.resvalue_empty_0 name bound stmt) out) :
    Exact cfg st cx (loopCode labs key name bound stmt) out :=
  ForLoop.declarations hl (ForLoop.some_clean (guard_syntax name bound).clean)
    (ForLoop.some_clean (increment_source name).clean) hp init rest

end JsProof.JSCert.Typed.Invariant.Numeric
