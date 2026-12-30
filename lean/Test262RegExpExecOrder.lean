import Test262RegExpExecOrderLayout
import Test262IteratorFragments

/-! A balanced tree of locally checked productions binds every byte.
The assembled list feeds one execution with a shared heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace JsProof.Test262.RegExpExecOrder
open Objects
open StringScripts (State)
open RegExpInstanceStorage (Active)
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
def world (suffix : List Object) (extra : State) (active : Option Active) (saved : Option ObjectId)
    (hooks : List Method) :
    Frame := ⟨⟨RegExpExecOrder.initial.nodes ++ suffix,extra⟩,active,saved,hooks⟩

theorem stop (h : Frame) : run h [] = some h := rfl

theorem advance (h t : Frame) (b : Command) (bs : List Command) (u : Frame)
    (here : action h b = some t) (rest : run t bs = some u) : run h (b :: bs) = some u := by
  rw [run,here]
  exact rest

theorem checked_script (items : Program) (p : Plan) (t : Frame)
    (assembled : produced items = some p)
    (good : permitted p = true)
    (steps : run first p.commands = some t) : check items = true := by
  rw [check,execute,assembled]
  change (evaluate p).isSome = true
  rw [evaluate,ite_eq_left good,steps]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ head body p, effective = script strict (head ++ body) ∧ headerOK head = true ∧
    IteratorFragments.Spells line true p body ∧ Verified p

theorem pass {src header body : String} (snapshot : Snapshot body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (done : check snapshot.rows = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,snapshot.rows,congrArg (script strict) bind,comment,
    snapshot.same ▸ snapshot.tree.source,verified done⟩

end JsProof.Test262.RegExpExecOrder
