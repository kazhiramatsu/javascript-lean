import JPreservationLocalStatement
import JPreservationLocalTest

/-!
The order in x = y = expr is observable in the post-store. The right
evaluation may mutate variables itself. These results require the two
cells at the instant of the first write, not before the expression.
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

variable {post : St} {p : E .t_expr} {req : E (.request .t_value)} {r : Branch.Receipt}

variable {other : Bool} {a second : T}

theorem nested_update (bridge : Projects (Execution.Derives cfg))
    (left : Resolution cfg st cx a strict l)
    (right : Resolution cfg st cx k strict l)
    (rhs : Evaluation cfg st cx x post v)
    (first : Cell post.val l d k free old) (last : Cell post.val l d a other second)
    (different : a ≠ k) :
    ∃ next : St,
      Evaluation cfg st cx (assign (identifier a) (assign (identifier k) x)) next v ∧
      next.val = storeValue (storeValue post.val l d k free v)
        l (table d k free v) a other v ∧
      Cell next.val l (table (table d k free v) a other v) k free v ∧
      Cell next.val l (table (table d k free v) a other v) a other v := by
  have inner := right.assign rhs first bridge
  have saved := first.write_other rhs.result last different
  have outer := left.assign inner saved bridge
  have written : Cell (first.after rhs.result).val l (table d k free v) k free v :=
    first.install first.name free rhs.result
  exact ⟨_,outer,rfl,saved.write_other inner.result written (Ne.symm different),
    saved.install saved.name other inner.result⟩

theorem nested_same (bridge : Projects (Execution.Derives cfg))
    (h : Resolution cfg st cx k strict l)
    (rhs : Evaluation cfg st cx x post v)
    (cell : Cell post.val l d k free old) :
    Evaluation cfg st cx (assign (identifier k) (assign (identifier k) x))
      (cell.after rhs.result) v := by
  have inner := h.assign rhs cell bridge
  have written : Cell (cell.after rhs.result).val l (table d k free v) k free v :=
    cell.install cell.name free rhs.result
  have outer := h.assign inner written bridge
  have same : written.after inner.result = cell.after rhs.result :=
    Subtype.ext (overwrite cell.state l d k free v v)
  rwa [same] at outer

theorem write_observed (bridge : Projects (Execution.Derives cfg))
    (h : Resolution cfg st cx k strict l)
    (rhs : Evaluation cfg st cx x post v)
    (cell : Cell post.val l d k free old)
    {xs : List T} (first : (cx.val.atN 0).args = l :: xs) :
    let final := cell.after rhs.result
    let term := assign (identifier k) x
    Effect cfg st.val cx.val (asStatement term) final.val (result "normal" v) ∧
    Branch.Test cfg st.val cx.val term final.val (Branch.truth v) ∧
    Evaluation cfg final cx (identifier k) final v ∧
    (v ≠ old → final.val ≠ post.val) := by
  have updated := h.assign rhs cell bridge
  have installed : Cell (cell.after rhs.result).val l (table d k free v) k free v :=
    cell.install cell.name free rhs.result
  have resolved := installed.shadows (cfg := cfg) (h.context.later updated.frame) h.mode first
  exact ⟨updated.statement,updated.test bridge,resolved.read installed,cell.changed⟩

end JsProof.JSCert.Typed.Invariant.Local
