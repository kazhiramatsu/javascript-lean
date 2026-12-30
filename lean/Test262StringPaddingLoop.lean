import Test262StringPaddingLoopRun
import Test262IteratorFragments

/-! A balanced tree of locally checked productions binds every byte.
The assembled list fixes the trap, argument expressions and loop bounds. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace JsProof.Test262.StringPaddingLoop
open Objects
open StringScripts (World State getter Argument)
open PrimitiveHome (key)
open Values (Datum Text)

structure Snapshot (body : String) where
  tree : IteratorFragments.Chunk line true body
  rows : Program
  same : tree.items = rows

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ head body p, effective = script strict (head ++ body) ∧ headerOK head = true ∧
    IteratorFragments.Spells line true p body ∧ Verified p

theorem pass {src header body : String} (snapshot : Snapshot body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (done : check snapshot.rows = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,snapshot.rows,congrArg (script strict) bind,comment,
    snapshot.same ▸ snapshot.tree.source,verified done⟩

end JsProof.Test262.StringPaddingLoop
