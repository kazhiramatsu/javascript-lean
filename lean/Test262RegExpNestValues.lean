import Test262RegExpNestExec

/-! The expected array is allocated after exec. Every subsequent
write preserves the original result and the projected prototypes.
Both ordinary named assignments must successfully create a property. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNest
open Objects
open Values (Text)
open StringScripts (World getter)
open Objects.RegExpNest (Dense indexed metadata zero value)
open RegExpUnit (indexKey inputKey)

structure Frame (s : Text) (m j : Nat) (h : World) (o : Object) : Prop where
  roots : Roots h
  spare : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ pushId
  separate : j ≠ answer
  actualAt : h.node answer = some (actual s m)
  expectedAt : h.node j = some o

theorem allocate (s : Text) (m : Nat) (o : Object) :
    let h := afterExec s m
    Frame s m h.nodes.length (h.allocate o).2 o := by
  have node : (afterExec s m).node answer = some (actual s m) := world.node_allocate _
  have base := roots s m
  exact ⟨base.grow _,base.fresh,Nat.ne_of_gt (Heap.node_lt node),
    Heap.allocate_preserves node _,Heap.node_allocate ..⟩

theorem Frame.update (old : Frame s m j h o) (next : Object) :
    Frame s m j (h.setNode j next) next :=
  ⟨old.roots.change old.spare _,old.spare,old.separate,
    (h.node_setNode_other (Ne.symm old.separate) _).trans old.actualAt,
    Heap.node_setNode old.expectedAt _⟩

theorem Frame.write (ok : Frame s m j h o) (openObject : o.extensible = true)
    (proto : o.prototype = some 1) (free : o.own k = none)
    (notPush : k ≠ pushKey) (notLength : k ≠ Assign.lengthKey) (v : Objects.Value) :
    Set getter h j k v (.object j) 3 (.normal true,h.setNode j (o.put k (.fresh v))) :=
  ⟨_,.parent ok.expectedAt free proto (ok.roots.clear notPush notLength),
    .absent (.create ok.expectedAt free openObject)⟩

structure Properties (s : Text) (j : Nat) (o : Object) (h t : World) : Prop where
  assignments : ∃ u, Set getter h j indexKey zero (.object j) 3 (.normal true,u) ∧
    Set getter u j inputKey (value s) (.object j) 3 (.normal true,t)
  array : ∃ n, Dense s n o ∧
    Arrays.writeElement o n true indexKey zero = (true,indexed o) ∧
    Arrays.writeElement (indexed o) n true inputKey (value s) = (true,metadata s o)

theorem Frame.properties (ok : Frame s m j h o) (dense : Dense s n o) :
    ∃ t, Properties s j o h t ∧ Frame s m j t (metadata s o) := by
  have index := ok.write dense.openObject dense.proto
    (dense.free indexKey rfl (by decide)) (by decide) (by decide) zero
  have middle := ok.update (indexed o)
  have absent : (indexed o).own inputKey = none := by
    rw [indexed,Object.own_put_other _ (show inputKey ≠ indexKey by decide)]
    exact dense.free _ rfl (by decide)
  have input := middle.write dense.openObject dense.proto absent (by decide) (by decide) (value s)
  exact ⟨_,⟨⟨_,index,input⟩,n,dense,dense.writes⟩,middle.update _⟩

end JsProof.Test262.RegExpNest
