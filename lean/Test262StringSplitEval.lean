import Test262StringSplitEvalRead
import Test262IteratorFragments

/-! A balanced tree of locally checked productions binds every byte.
Each row is checked separately against the declared regexp. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace JsProof.Test262.StringSplitEval
open Objects
open StringScripts (State)
open PrimitiveHome (key)
open Values (Datum Text)

structure Snapshot (body : String) where
  tree : IteratorFragments.Chunk line true body
  rows : Program
  same : tree.items = rows

structure Certificate (body : String) where
  syntaxTree : Snapshot body
  checked : check syntaxTree.rows = true

theorem stop (s : Text) : series s [] = true := rfl

theorem detached (s : Text) (r : Row) (c : Call)
    (formed : parse r.code = some c)
    (compared : agrees s c r.want = true) : accept s r = true := by
  rw [accept,formed]
  exact compared

theorem advance (s : Text) (r : Row) (rs : List Row)
    (here : accept s r = true) (rest : series s rs = true) : series s (r::rs) = true :=
  Bool.and_eq_true_iff.mpr ⟨here,rest⟩

theorem checked_script (items : Program) (p : Plan)
    (assembled : produced items = some p)
    (ready : allocated p.sample = true)
    (ok : series p.sample p.rows = true) : check items = true := by
  rw [check,assembled]
  exact Bool.and_eq_true_iff.mpr ⟨ready,ok⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ head body p, effective = script strict (head ++ body) ∧ headerOK head = true ∧
    IteratorFragments.Spells line true p body ∧ Verified p

theorem pass {src header body : String} (snapshot : Snapshot body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (done : check snapshot.rows = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,snapshot.rows,congrArg (script strict) bind,comment,
    snapshot.same ▸ snapshot.tree.source,verified done⟩

end JsProof.Test262.StringSplitEval
