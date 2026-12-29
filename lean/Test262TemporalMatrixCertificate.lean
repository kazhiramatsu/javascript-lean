import Test262TemporalMatrixEval
import Test262TemporalMoveStaged

/-!
Check declarations in small groups and rows independently. Each row
receives the same complete immutable store. The final composition
binds that store to the original declarations and every table row.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 220000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrix
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State storedDate Scope)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

namespace Staged

def validRows (c : Context) (st : Store) (xs : List Row) := xs.all (Row.check c st)

theorem append (c : Context) (st : Store) (a b : List Row)
    (h : validRows c st a) (k : validRows c st b) : validRows c st (a ++ b) := by
  unfold validRows at *
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,k⟩

theorem finish (c : Context) (p : Program) (last : Store)
    (h : ready p) (decl : TemporalMove.Staged.Segment c {} p.declarations last)
    (rows : validRows c last p.entries) : verify c p := by
  unfold verify
  refine Bool.and_eq_true_iff.mpr ⟨h,?_⟩
  rw [decl.runOK]
  exact rows

inductive Certificate (body : String) : Prop where
  | mk (ctx : Context) (tree : IteratorFragments.Chunk (read ctx) true body)
      (program : Program) (assembled : assemble tree.items = some program)
      (accepted : verify ctx program = true) : Certificate body

end Staged

end JsProof.Test262.TemporalMatrix
