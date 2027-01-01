import JPreservationForRound
import JPreservationSeriesLiteral
import JPreservationLocalTest

/-!
Factor the variable access assumptions out of the counted loop. Both
the declaration and assignment paths must execute the actual put, and
the test performs a fresh identifier lookup in the resulting state.
The construction below uses ordinary mutable declarative bindings.
-/
namespace JsProof.JSCert.Typed.Invariant.ForLoop
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Switch (Exact direct fields5 fields6)
variable {cfg : Input} {st next : St} {cx : Ctx} {o prior : Out}
variable {labs : Switch.Labels} {p : Stmt} {m : Switch.Saved}
variable {guard change : E (.opt .t_expr)} {r x v : T}

open Local (Cell Evaluation Resolution)
variable {key : E .t_string} {b strict free : Bool} {l d old : T} {xs : List T}

def boolean (b : Bool) := Script.Series.expr (.node "literal_bool" [flag b])
def constant (b : Bool) : Branch.Expr := ⟨boolean b,Script.Series.expr_typed (.boolean b)⟩
def store (k : T) (b : Bool) := Local.assign (Local.identifier k) (boolean b)
def decl (key : E .t_string) (b : Bool) : Local.Items :=
  F.sym47 (F.sym42 key (F.Some_1 (constant b))) F.nil_0

structure SetBit (cfg : Input) (st : St) (cx : Ctx) (key : E .t_string)
    (b : Bool) (next : St) : Prop where
  keyName : Name key.val
  declarations : Local.Declarations cfg st cx (decl key b) next
  assignment : Evaluation cfg st cx (store key.val b) next (flag b)
  condition : Evaluation cfg next cx (Local.identifier key.val) next (flag b)

theorem SetBit.test (h : SetBit cfg st cx key b next)
    (bridge : Projects (Execution.Derives cfg)) :
    Branch.Test cfg next.val cx.val (Local.identifier key.val) next.val b := by
  have check := h.condition.test bridge
  cases b <;> exact check

theorem constant_source (b : Bool) : Source .t_expr (boolean b) :=
  Script.Series.expr_source (.boolean b)

theorem decl_eq (hk : Name key.val) (b : Bool) :
    (decl key b).val = Local.initializedList key.val (boolean b) := by
  have head := Local.initialized_eq (name := key) (p := constant b) hk (constant_source b)
  have source : Source Local.itemType (F.sym42 key (F.Some_1 (constant b))).val := by
    rw [head]
    exact .pair (.text hk) (.some (constant_source b))
  have nil : (F.nil_0 : Local.Items).val = nilV := compute_eq (xs := []) r321 rfl rfl
  rw [decl,Local.item_cons source (tail := F.nil_0) (by rw [nil]; exact .nil),head,nil]
  rfl

theorem set_cell (bridge : Projects (Execution.Derives cfg))
    (cell : Cell st.val l d key.val free old) (context : Context st.val cx.val)
    (mode : cx.val.atN 3 = flag strict) (stack : (cx.val.atN 0).args = l :: xs)
    (b : Bool) :
    ∃ new : St, SetBit cfg st cx key b new ∧
      new.val = Local.storeValue st.val l d key.val free (flag b) ∧
      Cell new.val l (Local.table d key.val free (flag b)) key.val free (flag b) := by
  have left : Resolution cfg st cx key.val strict l := cell.shadows context mode stack
  have right : Evaluation cfg st cx (boolean b) st (flag b) :=
    Local.evaluated cell.state context bridge (.literal (.boolean b))
  have write := left.assign right cell bridge
  have updated : Cell (cell.after right.result).val l
      (Local.table d key.val free (flag b)) key.val free (flag b) :=
    cell.install cell.name free right.result
  have lookup : Resolution cfg (cell.after right.result) cx key.val strict l :=
    updated.shadows (context.later write.frame) mode stack
  have init := left.initializer right (cell.write right.result strict)
  exact ⟨_,⟨cell.name,Local.single_decl init,write,lookup.read updated⟩,rfl,updated⟩

end JsProof.JSCert.Typed.Invariant.ForLoop
