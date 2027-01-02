import FlowResizeBorrowedSliceRun

/-! The budget of nine used by the staged interpreter follows
from its source bound. The count is taken from the pre-coercion
length and the resulting plan performs at most one final write
after those indexed copies. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.BorrowedSlice
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open IteratorResizeCallback (Memory)
open IteratorResize (Buffer Region Image owner extent span)
open GeneratorMeta (V num)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Assign (lengthKey indexKey)
open TypedArrayResize (format)
open Flow.Linear (effect fetch require isolate)
open Values (Datum)
variable {a : Slice} {big le : Bool} {e : Element} {s : Buffer} {h t : Memory}
  {b after : Block} {i j k n : Nat} {args : List V}
open Objects.ArraySearch (Offset)
open Objects (Heap)
open IteratorResizeSlice (request reset)
open Objects.ArrayEdit (Ops relative count_le)

def cut (args : List V) : Objects.ArrayEdit.Request := ⟨.slice,.object owner,args⟩

theorem allocated_short {S : Type} {ops : Ops S} {h t : Heap S}
    {p : Objects.ArrayEdit.Plan} {x y : Offset}
    (small : n ≤ 8)
    (alloc : Objects.ArrayEdit.allocate ops h (cut args) i n x y = some (.normal p,t)) :
    p.script.length ≤ 9 := by
  unfold Objects.ArrayEdit.allocate at alloc
  dsimp only at alloc
  split at alloc
  · cases alloc
  · obtain ⟨⟨reply,after⟩,_,eq⟩ := Objects.Assign.map_some alloc
    cases reply with
    | normal target =>
      cases eq
      rw [Objects.ArrayEdit.work_exact]
      change (cut args).count n (relative n x) y + 0 + 1 ≤ 9
      exact Nat.succ_le_succ (Nat.le_trans (count_le ..) (Nat.le_trans (Nat.sub_le ..) small))
    | _ => cases eq

theorem prepared_short {S : Type} {ops : Ops S} {h u v t : Heap S}
    {p : Objects.ArrayEdit.Plan} {measured : Offset}
    (boxed : Objects.ArraySearch.toObject ops.base h (cut args).receiver = some (.normal i,u))
    (got : Objects.ArrayEdit.measure ops u i = some (.normal measured,v))
    (small : Objects.ArraySearch.toLength measured ≤ 8)
    (ok : Objects.ArrayEdit.prepare ops h (cut args) = some (.normal p,t)) :
    p.script.length ≤ 9 := by
  rw [Objects.ArrayEdit.prepare,boxed] at ok
  dsimp only [Option.bind,Objects.Outcome.bind] at ok
  rw [got] at ok
  dsimp only [Option.bind,Objects.Outcome.bind] at ok
  obtain ⟨⟨first,m⟩,_,tail⟩ := Objects.Assign.bind_some_iff.mp ok
  cases first with
  | normal x =>
    obtain ⟨⟨last,k⟩,_,allocated⟩ := Objects.Assign.bind_some_iff.mp tail
    cases last with
    | normal y => exact allocated_short (args:=args) (i:=i) (h:=k) (x:=x) (y:=y) small allocated
    | _ => cases allocated
  | _ => cases tail

theorem short (image : Image e le s b) (r : Region) : (r.record e b).length.getD 0 ≤ 8 := by
  rw [IteratorResize.measured image]
  cases valid : r.length s.size with
  | none => exact Nat.zero_le _
  | some m =>
    exact Nat.le_trans (Nat.le_add_left m r.offset) (Nat.le_trans (IteratorResize.room valid) image.bound)

end JsProof.Test262.BorrowedSlice
