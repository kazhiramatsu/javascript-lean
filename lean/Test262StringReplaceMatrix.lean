import Test262StringReplaceMatrixRead
import Test262IteratorFragments

/-! Balanced replay binds every source byte and then checks the
declarations, table, each stand-alone assertion and each group. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.StringReplaceMatrix
open Objects
open Values (Text Number)
open LiteralCallback (Body Piece)
open LiteralMatrix (Row Loop Query data)
open LiteralProtocol (Home Own text)

structure Snapshot (body : String) where
  tree : IteratorFragments.Chunk line true body
  rows : Program
  same : tree.items = rows

structure Certificate (body : String) where
  syntaxTree : Snapshot body
  checked : check syntaxTree.rows = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ head body p, effective = script strict (head ++ body) ∧ headerOK head = true ∧
    IteratorFragments.Spells line true p body ∧ Verified p

theorem pass {src header body : String} (snapshot : Snapshot body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (done : check snapshot.rows = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,snapshot.rows,congrArg (script strict) bind,comment,
    snapshot.same ▸ snapshot.tree.source,verified done⟩

end JsProof.Test262.StringReplaceMatrix
