import Test262StringDefaultHintRun
import Test262IteratorFragments

/-! A balanced tree of locally checked productions binds every byte.
The assembled list feeds one execution with a shared heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace JsProof.Test262.StringDefaultHint
open Objects
open StringScripts (World State getter Argument)
open PrimitiveHome (key)
open Values (Datum Text)

structure Snapshot (body : String) where
  tree : IteratorFragments.Chunk line true body
  rows : Program
  same : tree.items = rows

structure Certificate (body : String) where
  syntaxTree : Snapshot body
  checked : check syntaxTree.rows = true

/-- Static initial nodes are shared. The equality for each step still
compares all nodes and every mutable field, including the environment. -/
def world (suffix : List Object) (extra : State) : World :=
  ⟨StringCreation.initial.nodes ++ suffix,extra⟩

theorem stop (h : World) : run h [] = some h := rfl

theorem advance (h t : World) (b : Block) (bs : List Block) (u : World)
    (here : action h b = some t) (rest : run t bs = some u) : run h (b :: bs) = some u := by
  rw [run,here]
  exact rest

theorem checked_script (items : Program) (bs : List Block) (t : World)
    (assembled : produced items = some bs)
    (steps : run StringCreation.initial bs = some t) : check items = true := by
  rw [check,execute,assembled]
  change (run StringCreation.initial bs).isSome = true
  rw [steps]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ head body p, effective = script strict (head ++ body) ∧ headerOK head = true ∧
    IteratorFragments.Spells line true p body ∧ Verified p

theorem pass {src header body : String} (snapshot : Snapshot body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (done : check snapshot.rows = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,snapshot.rows,congrArg (script strict) bind,comment,
    snapshot.same ▸ snapshot.tree.source,verified done⟩

end JsProof.Test262.StringDefaultHint
