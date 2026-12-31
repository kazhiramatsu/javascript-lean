import ObjectIntlNumberRebuildProjection

/-!
For every representable partition, map its ordinary value fields into
a fresh dense array and execute join on that exact result. The argument
is independent of the locale, numerical style and all part labels.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberRebuild
open Sign (Parts)
open DatePlain (text ids)
open DateFraction (pick join Fields mappedSlot assembled)
open ArrayCallback.DenseMap (Mapped)

structure Reduced (ps : Parts) (call : Calls Unit) (fn : ObjectId)
    (t : Heap Unit) (o : Object) : Prop where
  reads : Reads ps
  map : Mapped call (heap ps) t 0 fn (pick (erased ps)) none (ids 1 (erased ps))
  live : t.node (heap ps).nodes.length = some o
  size : Arrays.lengthOf o = some (ps.length,true)
  fields : Fields o 0 (erased ps)
  result : ArrayJoin.Executes (join o (heap ps).nodes.length) t (.object (heap ps).nodes.length)
    (text []) (.normal (formatted ps),t) ps.length

theorem reduced {ps : Parts} (small : ps.length ≤ Arrays.maxLength)
    (fits : (formatted ps).length ≤ 9007199254740991) (call : Calls Unit) (fn : Nat) :
    ∃ t o, Reduced ps call fn t o := by
  have count : (erased ps).length = ps.length := List.length_map dropKey
  have bound : (ids 1 (erased ps)).length ≤ Arrays.maxLength := by
    rw [DatePlain.length,count];exact small
  have node : (heap ps).node 0 = some (ArrayCallback.Dense.buffer none (ids 1 (erased ps))) := by
    change some (ArrayJoin.Dense.array id (ids 1 (erased ps))) = _
    rw [ArrayJoin.Dense.array];rfl
  obtain ⟨t,mapped⟩ := ArrayCallback.DenseMap.execute call fn (pick (erased ps)) node bound
  obtain ⟨o,got,_,_,size,_⟩ := mapped.shape
  rw [DatePlain.length] at size
  have fields : Fields o 0 (erased ps) := by
    intro i e seen
    have indexed := DatePlain.position seen 1
    rw [Nat.add_comm 1 i] at indexed
    have cell := mapped.output i _ (mappedSlot (pick (erased ps)) indexed)
    rw [ArrayCallback.DenseMap.field,got,pick,seen] at cell
    exact cell
  rw [← spelling] at fits
  have done := assembled (h:=t) (r:=(heap ps).nodes.length) size fields fits
  rw [count,spelling] at done
  rw [count] at size
  exact ⟨t,o,reads small,mapped,got,size,fields,done⟩

end JsProof.Objects.Intl.NumberRebuild
