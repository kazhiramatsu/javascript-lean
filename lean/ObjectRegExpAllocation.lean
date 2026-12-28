import ObjectRegExpInitialize

/-! ECMA-262 (2025) §§22.2.3.2 and 22.2.3.3. A freshly allocated
object starts with lastIndex undefined. The successful final strict
Set writes positive zero, leaving every earlier node unchanged. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpConstructor
open RegExpExec (lastKey)
variable {S : Type}

def complete (proto : ObjectId) : Object :=
  {prototype := some proto,properties := [(lastKey,.data zero true false false)]}

theorem replace_tail (xs : List Object) (x y : Object) :
    (xs ++ [x]).set xs.length y = xs ++ [y] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a :: (xs ++ [x]).set xs.length y = a :: (xs ++ [y])
    rw [ih]

theorem finalize (h : Heap S) (proto : ObjectId) :
    (h.allocate (raw proto)).2.setNode (h.allocate (raw proto)).1 (complete proto) =
      (h.allocate (complete proto)).2 := by
  dsimp only [Heap.allocate,Heap.setNode]
  rw [replace_tail]

theorem set_zero (h : Heap S) (proto : ObjectId) (setter : Calls S) (fuel : Nat) :
    let (i,t) := h.allocate (raw proto)
    Set setter t i lastKey zero (.object i) (fuel+1)
      (.normal true,(h.allocate (complete proto)).2) := by
  dsimp only
  apply set_iff.mpr
  rw [set,search,h.node_allocate]
  change writeData (h.allocate (raw proto)).2 lastKey zero
    (.object (h.allocate (raw proto)).1) = _
  rw [writeData,h.node_allocate]
  change some (Completion.normal true,(h.allocate (raw proto)).2.setNode
    (h.allocate (raw proto)).1 (complete proto)) = _
  rw [finalize]

theorem complete_preserves {h : Heap S} (old : h.node i = some o) (proto : ObjectId) :
    (h.allocate (complete proto)).2.node i = some o :=
  Heap.allocate_preserves old _

theorem plus_zero (proto : ObjectId) :
    (complete proto).own lastKey = some (.data (.primitive (.number .posZero)) true false false) :=
  rfl

end JsProof.Objects.RegExpConstructor
