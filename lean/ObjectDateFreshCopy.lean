import ObjectDateArgument
import ObjectDateRead

/-! Date slots are independent of the prototype and realm of the
argument. The two allocations in new Date(new OtherDate(n)) and the
subsequent slot read are fresh and preserve all pre-existing entries. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Dates.FreshCopy
variable {S : Type}

def stamp (n : Int) := Epoch.finite n

def make (w : World S) (p : ObjectId) (e : Epoch) :=
  w.push {prototype:=some p} (some e)

def pair (w : World S) (src dst : ObjectId) (e : Epoch) := make (make w src e) dst e

structure Copied (w : World S) (src dst : ObjectId) (e : Epoch) : Prop where
  valid : e.Valid
  inner : (make w src e).heap.node w.heap.nodes.length = some {prototype:=some src}
  step : ∀ ops symbol, Argument.Steps ops symbol (make w src e) (.object w.heap.nodes.length)
    (.normal e,(make w src e).heap)
  bypass : ∀ ops symbol, Argument.run ops symbol (make w src e) (.object w.heap.nodes.length)
    = some (.normal e,(make w src e).heap)
  distinct : w.heap.nodes.length ≠ (make w src e).heap.nodes.length
  outer : (pair w src dst e).heap.node (make w src e).heap.nodes.length =
    some {prototype:=some dst}
  oldSlot : (pair w src dst e).internal w.heap.nodes.length = some e
  newSlot : (pair w src dst e).internal (make w src e).heap.nodes.length = some e
  read : enter (pair w src dst e) (.object (make w src e).heap.nodes.length) [] (getter .getTime)
    = some (.normal e,pair w src dst e)
  kept : w.extendsHeap (pair w src dst e)

theorem normalized (ok : e.Valid) : Argument.normalize e = e := by
  cases e with
  | invalid => rfl
  | finite n => exact ite_eq_left ok

theorem copied (w : World S) (src dst : ObjectId) {e : Epoch} (ok : e.Valid) :
    Copied w src dst e := by
  obtain ⟨_,inner,before,first⟩ := w.pushed {prototype:=some src} (some e)
  obtain ⟨absent,outer,after,second⟩ :=
    (make w src e).pushed {prototype:=some dst} (some e)
  have lookup : (make w src e).slot (.object w.heap.nodes.length) =
      some (w.heap.nodes.length,e) := by
    rw [World.slot,make,before]
    rfl
  have step : ∀ ops symbol, Argument.Steps ops symbol (make w src e)
      (.object w.heap.nodes.length) (.normal e,(make w src e).heap) := by
    intro ops symbol
    have answer := Argument.Steps.bypass (ops:=ops) (symbol:=symbol) lookup
    rw [normalized ok] at answer
    exact answer
  have diff : w.heap.nodes.length ≠ (make w src e).heap.nodes.length := by
    intro eq
    rw [← eq] at absent
    cases absent.symm.trans inner
  exact ⟨ok,inner,step,fun ops symbol => Argument.run_iff.mpr (step ops symbol),diff,outer,
    ((second.2 _ _ inner).2.trans before),after,(same_heap (m:=.getTime) after rfl).1,
    World.append first second⟩

end JsProof.Objects.Dates.FreshCopy
