import FlowTypedRABCompare

/-! Recover the exact observed Datum list on a logical view whenever
the physical block is its current image. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAccess
open Flow.Linear (Code machine effect fetch require insist isolate sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open Objects.Assign (indexKey lengthKey)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Values (Datum)
open TypedArrayResize (format)
open GeneratorMeta (V num)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells atIndex concrete normalize)
open IteratorResizeEdit (Memory memory fromValue base)
open ForOf.Resize (scalar conversion load)
variable {e : Element} {le big : Bool} {s t : Buffer} {r : Region} {b d : Block}
  {i n x : Nat} {v : V}

open DataViewFlow (Trace)
open IteratorResizeEdit (Compared Equal)
open Flow.Linear (require_iff fetch_runs)
variable {xs : List Datum}

def items (r : Region) (e : Element) (i : Nat) : List Datum → Code Memory Unit
  | [] => .done ()
  | d::ds => .read fun h =>
    fetch (atIndex (format e).big r h.extra i) fun x =>
    fetch (normalize x) fun got => require (got = d) (items r e (i+1) ds)

theorem items_iff (image : Image e le s b) :
    Runs machine (items r e i xs) (memory s) () (memory t) ↔ Compared r e le b i xs ∧ t = s := by
  induction xs generalizing i with
  | nil =>
    rw [items,Runs.done_iff]
    exact ⟨fun h => ⟨.done,(congrArg Objects.Heap.extra h.2).symm⟩,fun ⟨_,h⟩ => ⟨rfl,by rw [h]⟩⟩
  | cons x xs ih =>
    rw [items,Runs.read_iff,show (memory s).extra = s from rfl,
      ← IteratorResizeCallback.projected image,fetch_runs]
    constructor
    · rintro ⟨value,seen,more⟩
      obtain ⟨d,converted,tail⟩ := fetch_runs.mp more
      obtain ⟨rfl,ran⟩ := require_iff.mp tail
      exact ⟨.step seen converted (ih.mp ran).1,(ih.mp ran).2⟩
    · rintro ⟨old,unchanged⟩
      cases old with
      | step seen converted tail =>
        exact ⟨_,seen,fetch_runs.mpr ⟨_,converted,require_iff.mpr ⟨rfl,ih.mpr ⟨tail,unchanged⟩⟩⟩⟩

def check (r : Region) (e : Element) (xs : List Datum) : Code Memory Unit :=
  .read fun h => require (cells r h.extra = xs.length) (items r e 0 xs)

theorem check_iff (image : Image e le s b) :
    Runs machine (check r e xs) (memory s) () (memory t) ↔ Equal r e le b xs ∧ t = s := by
  rw [check,Runs.read_iff,require_iff,items_iff image,Equal,IteratorResize.measured image,and_assoc]
  rfl

end JsProof.Test262.ResizeAccess
