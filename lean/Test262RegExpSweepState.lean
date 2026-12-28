import ObjectRegExpSweepTrace
import Test262RegExpGlyph
import Test262RegExpWordFrame

/-! A live receiver has its own writable lastIndex. The intrinsic
exec lookup runs through the ordinary prototype on every iteration.
No prior result array can be the receiver or a primordial object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSweep
open Objects
open Values (Number Text)
open StringScripts (World)
open StringFlags (Realm create)
open RegExpSteps (ops)
open RegExpModifier (Source initial createRx Entered)
open RegExpCore (Class)
open RegExpGlyph (Frame)
open RegExpCursor (Method)
open RegExpWord (slot)
open RegExpExec (lastKey)

structure Live (h : World) (i : ObjectId) (n : Nat) : Prop where
  known : Frame h
  separate : initial.heap.node i = none
  slotAt : h.node i = some (slot (.ofNat n))

variable {h : World} {i n : Nat}

theorem Live.method (old : Live h i n) : (Method.exec.lookup i).Read h := by
  have found := old.known StringFlags.prototype
    ((initial.heap.node StringFlags.prototype).getD {}) rfl
  exact ⟨_,.parent old.slotAt rfl rfl
    (.own found (d := BoxedBrand.link StringMatchIterator.builtinExec) rfl),.data⟩

theorem Live.cursor (old : Live h i n) :
    Get ops.getter h i lastKey (.object i) ops.fuel
      (.normal (.primitive (.number (.ofNat n))),h) :=
  ⟨_,.own old.slotAt (d := .data (.primitive (.number (.ofNat n))) true false false) rfl,.data⟩

theorem Live.update (old : Live h i n) (k : Nat) :
    ∃ t, RegExpCore.Written ops i k h (.normal true,t) ∧ Live t i k := by
  have own : (slot (.ofNat n)).own lastKey =
      some (.data (.primitive (.number (.ofNat n))) true false false) := rfl
  refine ⟨h.setNode i (slot (.ofNat k)),⟨_,.own old.slotAt own,
    .data (.replace old.slotAt own)⟩,?_,old.separate,Heap.node_setNode old.slotAt _⟩
  intro j x hit
  have ne : j ≠ i := by
    intro eq
    subst j
    rw [old.separate] at hit
    cases hit
  rw [Heap.node_setNode_other _ ne]
  exact old.known _ _ hit

theorem Live.extend (old : Live h i n) (o : Object) : Live (h.allocate o).2 i n :=
  ⟨old.known.grow _,old.separate,Heap.allocate_preserves old.slotAt _⟩

def literal (c : Class) (g : Bool) : RegExpContext.Literal :=
  ⟨⟨.basic (.one c),0,g,false,{}⟩,if g then [103] else []⟩

def compiled (q : Source) (c : Class) (g : Bool) :=
  Strings.allowed q.x.pattern && Strings.allowed q.x.code &&
    decide (RegExpModifier.compile q.x = some (literal c g))

theorem allocate {r : Realm} (known : Frame r.heap) (ok : compiled q c g = true) :
    ∃ i t, Entered r q (literal c g) i t ∧ Live t.heap i 0 := by
  obtain ⟨size,matchCode⟩ := Bool.and_eq_true_iff.mp ok
  have allowed : RegExpModifier.canEnter r.heap q = true := by
    rw [RegExpModifier.canEnter,RegExpGlyph.lookup (RegExpGlyph.name known),
      RegExpGlyph.lookup (RegExpGlyph.prototype known),size]
    cases q.construct <;> rfl
  have result : createRx r q = some (literal c g,create r q.x.code) := by
    rw [createRx,ite_eq_left allowed,of_decide_eq_true matchCode];rfl
  have fact := RegExpModifier.entered result
  refine ⟨_,_,fact,known.grow StringFlags.literal,?_,fact.receiver⟩
  cases earlier : initial.heap.node r.heap.nodes.length with
  | none => rfl
  | some a =>
    have seen := known _ _ earlier
    rw [fact.fresh] at seen
    cases seen

end JsProof.Test262.RegExpSweep
