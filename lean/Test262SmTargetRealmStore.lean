import Test262SmTargetRealmEval

/-!
The foreign constructor allocates through its own realm's prototype pair. Perform the ordinary write through the chain and read its result back.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetRealm
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype)

open EvalOtherRealm (Realm)

abbrev cell := FunctionNew.Base.fresh 0 (.object 6)
def instantiate (h : Store) := (h.allocate cell).2
def write (h : Store) (k : Key) (x : V) :=
  (instantiate h).setNode h.nodes.length (cell.put k (.fresh x))

def Safe (k : Key) :=
  (ordinaryPrototype 7).own k = none ∧ FunctionNew.root.own k = none

variable {h : Store} {k : Key} {x : V}

theorem preserve (hit : h.node i = some o) (key : Key) (v : V) :
    (write h key v).node i = some o := by
  have fresh : i ≠ h.nodes.length := by
    intro eq
    rw [eq] at hit
    exact nomatch (h.allocate_fresh cell).symm.trans hit
  rw [write,Heap.node_setNode_other _ fresh]
  exact Heap.allocate_preserves hit _

theorem Active.kept (ok : Active h) (key : Key) (v : V) : Active (write h key v) :=
  ⟨preserve ok.root _ _,preserve ok.parent _ _,preserve ok.callee _ _⟩

theorem count (h : Store) (key : Key) (v : V) :
    (write h key v).nodes.length = h.nodes.length+1 := by
  unfold write instantiate Heap.setNode Heap.allocate
  dsimp only
  rw [List.length_set,List.length_append]
  rfl

theorem installed (h : Store) (k : Key) (v : V) :
    (write h k v).node h.nodes.length = some (cell.put k (.fresh v)) :=
  Heap.node_setNode (h.node_allocate cell) _

theorem set (active : Active h) (safe : Safe k) :
    Objects.Set deny (instantiate h) h.nodes.length k x (.object h.nodes.length) 3
      (.normal true,write h k x) := by
  have obj : (instantiate h).node h.nodes.length = some cell := h.node_allocate cell
  have parent := Heap.allocate_preserves active.parent cell
  have root := Heap.allocate_preserves active.root cell
  exact ⟨none,.parent obj rfl rfl (.parent parent safe.1 rfl (.missing root safe.2 rfl)),
    .absent (.create obj rfl rfl)⟩

theorem read (h : Store) (k : Key) (v : V) :
    Get deny (write h k v) h.nodes.length k (.object h.nodes.length) 1 (.normal v,write h k v) :=
  ⟨_,.own (installed h k v) (Object.own_put ..),.data⟩

def assign (k : Key) (v : V) : FunctionNew.Base.Body Unit := fun i h => do
  let (.normal true,t) ← Objects.set deny h i k v (.object i) 3 | none
  pure (.normal .undef,t)

theorem construct (active : Active h) (safe : Safe k) :
    FunctionNew.Base.Constructed deny (assign k x) 0 7 1 h
      (.normal (.object h.nodes.length),write h k x) :=
  FunctionNew.Base.Constructed.entered (out:=(.normal .undef,write h k x)) active.read rfl
    (repack (set_iff.mp (set active safe)) rfl)

end JsProof.Test262.SmTargetRealm
