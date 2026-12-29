import Test262DateSubclassRealm

set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.DateSubclass
open Objects Objects.Dates
open GeneratorMeta (V key)
open ArrayCallback.Dense (base)
open Values (Number)

def getTime : Body Nat Epoch := fun _ e _ w => some (.normal e,w)

structure Constructed (w : W) (x : Number) (j i p : ObjectId) (t : W) : Prop where
  intrinsic : methods w
  dense : w.heap.node j = none
  literal : Arrays.literal (some 8) [some (.primitive (.number x))] = some (arg x)
  array : (args w x).heap.node j = some (arg x)
  dispatch : Reflection.Construct.select enabled (args w x).heap (.object 0) (some (.object 23)) =
    some (0,23)
  created : NewTarget.Created ops fallback (args w x) 23 x p i (TimeClip.run x) t
  reflected : Reflection.Construct.run enabled (base ops.calls) 1
    (NewTarget.build ops fallback (args w x) 0) (args w x).heap (.object 0) (.object j)
    (some (.object 23)) = some (.normal (.object i),t.heap)
  inspected : ∀ r, Lineage.objectGet r t.heap (.object i) = some (.normal (.object p),t.heap)
  count : t.heap.extra = w.heap.extra
  accessed : enter t (.object i) [] getTime = some (.normal (TimeClip.run x),t)
  read : ReadUTC .getTime (TimeClip.run x) (TimeClip.run x)

theorem constructed {w : W} {x : Number} {p : ObjectId} (pre : methods w)
    (selected : ConstructorRealm.Read ops 23 fallback (args w x).heap (.normal p,(args w x).heap)) :
    Constructed w x w.heap.nodes.length (args w x).heap.nodes.length p (made w x p) := by
  obtain ⟨fresh,array,_,_⟩ := w.pushed (arg x) none
  have result := NewTarget.created (x := x) rfl selected
  refine ⟨pre,fresh,rfl,array,rfl,result,NewTarget.reflected rfl array result,?_,rfl,?_,.getTime⟩
  · intro r
    rw [Lineage.object_agrees]
    exact Lineage.direct_iff.mpr ⟨_,result.node,rfl⟩
  · exact accepted result.slot [] getTime

structure Row where
  argument : Nat
  dateProto : Bool
  count : Nat
  time : Nat
  deriving Lean.ToExpr

def Row.x (r : Row) := Number.ofNat r.argument
def Row.check (r : Row) (fallbackCase : Bool) :=
  decide (r.dateProto = fallbackCase) && decide (r.count = 0) &&
  (Canonical.number (TimeClip.run r.x)).sameValue (.ofNat r.time)

structure Program where
  a : Row
  b : Row
  deriving Lean.ToExpr

def check (p : Program) := p.a.check false && p.b.check true

def Observed (r : Row) (fallbackCase : Bool) (w : W) (i p : ObjectId) :=
  IntrinsicOwn.Reads w.heap (if r.dateProto then 0 else 23) ConstructorRealm.protoKey (.object p) ∧
  w.heap.extra = r.count ∧
  (if fallbackCase then DateRealm.Resolved realm .getTime w i
   else DateRealm.Captured realm .getTime w ∧ DateRealm.Loaded realm w) ∧
  (Canonical.number (TimeClip.run r.x)).sameValue (.ofNat r.time) = true

def Verified (p : Program) :=
  let x := p.a.x
  let y := p.b.x
  initial.heap.node 23 = some (child (.object 24)) ∧ initial.heap.node 24 = some childProto ∧
  Constructed initial x 25 26 24 (first x) ∧ Observed p.a false (first x) 26 24 ∧
  Changed x ∧ Constructed (replace x) y 27 28 1 (second x y) ∧
  Observed p.b true (second x y) 28 1 ∧ (second x y).internal 26 = some (TimeClip.run x)

theorem verified {p} (ok : check p = true) : Verified p := by
  have one : Constructed initial p.a.x 25 26 24 (first p.a.x) :=
    constructed (ready rfl rfl rfl rfl rfl rfl rfl rfl) (ConstructorRealm.read_iff.mp rfl)
  have two : Constructed (replace p.a.x) p.b.x 27 28 1 (second p.a.x p.b.x) :=
    constructed (ready rfl rfl rfl rfl rfl rfl rfl rfl) (ConstructorRealm.read_iff.mp rfl)
  have old : methods (first p.a.x) := ready rfl rfl rfl rfl rfl rfl rfl rfl
  have last : methods (second p.a.x p.b.x) := ready rfl rfl rfl rfl rfl rfl rfl rfl
  simp only [check,Row.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨protoA,countA⟩,seenA⟩,⟨⟨protoB,countB⟩,seenB⟩⟩ := ok
  refine ⟨rfl,rfl,one,?_,changed _,two,?_,rfl⟩
  · refine ⟨?_,countA.symm,⟨old.1.captured,old.1.loaded⟩,seenA⟩
    rw [protoA]
    exact fun _ => get_iff.mpr rfl
  · refine ⟨?_,countB.symm,?_,seenB⟩
    · rw [protoB]
      exact fun _ => get_iff.mpr rfl
    · exact DateRealm.resolved last.1 ⟨two.created.node,two.created.slot,two.created.valid⟩

end JsProof.Test262.DateSubclass
