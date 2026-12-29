import Test262TypedSortAdjustCompare
import Test262TypedSortResizeFlow
import ObjectTypedSortAbort

/-!
Every call first resizes the same unshared buffer to the captured byte
size. A second resize to the same length is not skipped. It preserves all
currently observable cells even if the underlying block is replaced.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortAdjust
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResize.Read (nat width)
open KeyedTable.Read (take Reader Atom)
open ByteConversions (Column)
open IteratorResizeEdit (pack unpackCells transfer Packet)
open TypedArrayResize (format)
open TypedSortResize (full writes numbers observes)
open IteratorResizeCallback (emitted cells)
open Resizable (Block)
open TypedArrays.NatSort (scalar datum sign)
open TypedArrays.Order (Allowed Query)
open TypedArrays.Order.Abort (issue)
open Resizable (Resize)

def initial := unpackCells source

inductive Steps (e : Element) (n : Nat) : Block → List Query → Block → Prop where
  | done : Steps e n b [] b
  | next :
      issue q = ⟨.undef,[q.1,q.2]⟩ →
      Resize 0 b (n * e.bytes) true (true,t) →
      relation q.1 q.2 = some i → Exact i →
      Steps e n t qs d → Steps e n b (q::qs) d

variable {b : Block} {e : Element} {le : Bool} {n : Nat} {s : Buffer} {qs : List Query}

theorem repeated (image : Image e le s b) :
    ∃ t, Resize 0 b (s.size * e.bytes) true (true,t) ∧ Image e le s t := by
  obtain ⟨t,moved,after⟩ := image.change image.bound
  refine ⟨t,moved,after.bound,after.size,after.max,?_⟩
  intro i live
  have hit := after.atIndex i live
  rw [Buffer.after] at hit
  simpa only [ite_eq_left live] using hit

theorem later (image : Image e le s b) (ok : Queries (format e).big qs) :
    ∃ d, Steps e s.size b qs d ∧ Image e le s d := by
  induction qs generalizing b with
  | nil => exact ⟨b,.done,image⟩
  | cons q qs ih =>
    obtain ⟨i,k,returns⟩ := answer ok
    obtain ⟨t,moved,cells⟩ := repeated image
    obtain ⟨d,tail,after⟩ := ih cells (fun x hx => ok x (.tail q hx))
    exact ⟨d,.next rfl moved returns k tail,after⟩

theorem steps (image : Image e le initial b) (bound : n ≤ 8) (ok : Queries (format e).big qs)
    (nonempty : qs ≠ []) :
    ∃ d, Steps e n b qs d ∧ Image e le (initial.after n) d := by
  cases qs with
  | nil => exact False.elim (nonempty rfl)
  | cons q qs =>
    obtain ⟨i,k,returns⟩ := answer ok
    obtain ⟨t,moved,cells⟩ := image.change bound
    obtain ⟨d,tail,after⟩ := later (qs:=qs) cells (fun x hx => ok x (.tail q hx))
    exact ⟨d,.next rfl moved returns k tail,after⟩

theorem no_resize (image : Image e le initial b) (empty : Steps e n b [] d)
    (different : n ≠ 4) : ¬ Image e le (initial.after n) d := by
  cases empty
  intro post
  have eq : n * e.bytes = 4 * e.bytes := post.size.symm.trans image.size
  exact different (Nat.eq_of_mul_eq_mul_right e.positive eq)
end JsProof.Test262.TypedSortAdjust
