import FlowClassStringOverrideFile
import Test262StringCustom

/-! The earlier declaration contract specifies two cells in a proposed heap. The concrete allocator additionally preserves every other cell. Keep these contracts separate. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCustom.CustomFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (V fire fires)
open StringOverride (Linked declare)
open StringOverride.OverrideFlow (allocate allocate_iff)
open StringFactory (keys)

structure Candidate where
  fn : ObjectId
  parent : ObjectId
  heap : World

def Cells (p : Candidate) :=
  p.heap.node p.fn = some (StringOverride.functionNode p.parent) ∧
  p.heap.node p.parent = some (Strings.Factory.prototypeNode keys 0 p.fn)

theorem cells_iff {h : World} {p : Candidate} :
    h.node p.fn = none ∧ p.fn ≠ p.parent ∧ Cells p ↔ Linked h p.fn p.parent p.heap := by
  constructor
  · rintro ⟨fresh,ne,fn,pt⟩
    refine ⟨fresh,ne,fn,pt,?_,?_⟩
    · exact ⟨_,.own fn (Object.own_put {prototype := some 34} keys.prototype
        (.data (.object p.parent) true false false)),.data⟩
    exact ⟨_,.own pt (Object.own_put {prototype := some 0} keys.constructor
      (.data (.object p.fn) true false true)),.data⟩
  rintro ⟨fresh,ne,fn,pt,_⟩
  exact ⟨fresh,ne,fn,pt⟩

def boundary (p : Candidate) : Flow.Linear.Code World (ObjectId × ObjectId) :=
  .read fun h =>
    insist (decide (h.node p.fn = none ∧ p.fn ≠ p.parent)) <|
    insist (decide (p.heap.node p.fn = some (StringOverride.functionNode p.parent))) <|
    insist (decide (p.heap.node p.parent = some (Strings.Factory.prototypeNode keys 0 p.fn))) <|
      .write p.heap (.done (p.fn,p.parent))

theorem boundary_iff {p h fn parent u} :
    Runs machine (boundary p) h (fn,parent) u ↔
    Linked h p.fn p.parent p.heap ∧ fn = p.fn ∧ parent = p.parent ∧ u = p.heap := by
  rw [boundary,Runs.read_iff,Flow.Linear.insisting,Flow.Linear.insisting,Flow.Linear.insisting,
    Runs.write_iff,← cells_iff]
  constructor
  · rintro ⟨a,b,c,done⟩
    cases done
    obtain ⟨fresh,ne⟩ := of_decide_eq_true a
    exact ⟨⟨fresh,ne,of_decide_eq_true b,of_decide_eq_true c⟩,rfl,rfl,rfl⟩
  rintro ⟨⟨fresh,ne,fn,pt⟩,rfl,rfl,rfl⟩
  exact ⟨decide_eq_true ⟨fresh,ne⟩,decide_eq_true fn,decide_eq_true pt,.done⟩

end JsProof.Test262.StringCustom.CustomFlow
