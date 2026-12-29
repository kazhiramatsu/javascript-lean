import Test262TypedRABSetSourceRow
import ObjectTypedRegion

/-!
The actual conditional expression yields a fixed 6-lane buffer for
true and a 6-of-8 resizable one for false. The latter view has no
explicit count. Both views occupy a second block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetSource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (big)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot exactCell Filled)
open TypedSetCopy (Contents)
open TypedCtorCopy (readAt)
open DataViews (Bytes zeros)
open ForOf.Resize (scalar conversion)
open ByteConversions (Column atIndex)
open IteratorResizeEdit (cell pack unpackCells)
open IteratorResize (Buffer Region Image Name owner extent)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open Resizable (Block)
open TypedRABOrigin (Cells Sampled Compared values column below)


def dst (fixed : Bool) (d : Element) : Witness :=
  ⟨owner+1,⟨d,1,0,if fixed then some 6 else none⟩,.live (6*d.bytes)⟩

def buffer (fixed : Bool) (d : Element) : Block :=
  ⟨6*d.bytes,(if fixed then 6 else 8)*d.bytes,zeros⟩

def request (fixed : Bool) (d : Element) : TypedArrays.Region.Input Block :=
  ⟨d,1,fixed,fun h => (.ok 0,h),none,fun h => .live h.size⟩

def Constructed (fixed : Bool) (d : Element) :=
  TypedArrays.Region.Constructed (request fixed d) (owner+1) (buffer fixed d)
    (.ok (dst fixed d),buffer fixed d)

theorem constructed (fixed : Bool) (d : Element) : Constructed fixed d := by
  cases fixed
  · exact .aligned (start:=0) rfl (Nat.zero_mod _) (.omitted rfl
      (.success rfl (.auto rfl (Nat.zero_le _))))
  have size : (6*d.bytes-0)/d.bytes = 6 := by cases d <;> rfl
  have ok := TypedArrays.Region.Extent.implicit (e:=d) (fixed:=true)
    (size:=6*d.bytes) (start:=0) rfl (Nat.mul_mod_left 6 d.bytes) (Nat.zero_le _)
  rw [size] at ok
  exact .aligned (start:=0) rfl (Nat.zero_mod _) (.omitted rfl (.success rfl ok))

theorem length (fixed : Bool) (d : Element) : (dst fixed d).length = some 6 := by
  cases fixed <;> cases d <;> rfl

structure Target (fixed : Bool) (d : Element) (le : Bool) (xs : Row) (h : Bytes) : Prop where
  count : xs.length = 6
  contents : Contents (dst fixed d) le h (entries d xs)

def initial : Row := List.replicate 6 0

theorem start (fixed : Bool) (d : Element) (le : Bool) : Target fixed d le initial zeros := by
  refine ⟨rfl,contents ?_⟩
  intro i _
  have zero : ∀ n i, cell (List.replicate n 0) i = 0 := by
    intro n i
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      cases i with
      | zero => rfl
      | succ i => exact ih i
  change (format d).decode (DataViews.pack (zeros 1) le (0+i*d.bytes) d.bytes) =
    .primitive (scalar d (cell (List.replicate 6 0) i))
  rw [DataViews.pack_zero (bytes:=zeros) (buffer:=1) (fun _ => rfl),zero]
  exact ForOf.Resize.zero d

variable {fixed le : Bool} {d : Element} {xs ys : Row} {h t : Bytes} {i : Nat}

theorem Target.size (s : Target fixed d le xs h) :
    (dst fixed d).length = some (entries d xs).length := by rw [width,s.count,length]

theorem Target.compare (s : Target fixed d le xs h) (want : xs = ys) :
    Compared (dst fixed d) le h 6 (cell xs) ys := by
  apply TypedRABOrigin.compared (length fixed d) (by decide)
  · intro i lt
    exact read_row s.contents (s.count.symm ▸ lt)
  exact (rebuild xs s.count).trans want

theorem Target.next (s : Target fixed d le xs h)
    (done : Contents (dst fixed d) le t (TypedSetCopy.overlay (entries d xs) (entries d ys) i)) :
    Target fixed d le (replace xs ys i) t := by
  refine ⟨(replace_length ..).trans s.count,?_⟩
  rw [overlay]
  exact done

def combine (src dst : Bytes) : Bytes := fun id => if id = 0 then src id else dst id

theorem Target.combine (s : Target fixed d le xs h) (src : Bytes) :
    Target fixed d le xs (combine src h) := by
  refine ⟨s.count,?_⟩
  intro i v hit
  exact s.contents i v hit
end JsProof.Test262.TypedRABSetSource
