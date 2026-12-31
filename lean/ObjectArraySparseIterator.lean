import ObjectArrayLiteralIterator
import ObjectArrayLength

/-! A fresh Array(n) has a length but no indexed elements. Its values iterator observes actual undefined values even when the source is entirely sparse. Only the index-relevant prototype projection is retained. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.Indexed.Holes
open Assign (indexKey lengthKey)

def source (n : Nat) := Arrays.build (some 1) n []
def proto := Arrays.build (some 0) 0 []
def initial (n : Nat) : Heap Unit := ⟨[{},proto,source n],()⟩

structure Present (h : Heap Unit) (n : Nat) : Prop where
  obj : h.node 2 = some (source n)
  parent : h.node 1 = some proto
  root : h.node 0 = some {}

theorem constructed {n} (ok : n ≤ Arrays.maxLength) :
    Arrays.Constructs (some 1) [number n] (some (source n)) ∧ Present (initial n) n :=
  ⟨.length (Arrays.asLength_natural ok),⟨rfl,rfl,rfl⟩⟩

theorem absent {k} (small : k < Arrays.maxLength) (p n) :
    (Arrays.build p n []).own (indexKey k) = none := by
  change (if indexKey k = lengthKey then some (Arrays.lengthDesc n true) else none) = none
  exact ite_eq_right (Arrays.indexKey_not_length small)

theorem hole {h n k} (live : Present h n) (idx : k < Arrays.maxLength) :
    read h 2 (indexKey k) = some .undef := by
  have path : Search h 2 (indexKey k) 3 none :=
    .parent live.obj (absent idx _ _) rfl
      (.parent live.parent (absent idx _ _) rfl (.missing live.root rfl rfl))
  have bound : 3 ≤ h.nodes.length := Heap.node_lt live.obj
  rw [read,(path.mono bound).run]
  rfl

theorem preserved {h u : Heap Unit} {n} (live : Present h n)
    (frame : ∀ i o, h.node i = some o → u.node i = some o) : Present u n :=
  ⟨frame _ _ live.obj,frame _ _ live.parent,frame _ _ live.root⟩

end JsProof.Objects.Iteration.Indexed.Holes
