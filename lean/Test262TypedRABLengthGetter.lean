import Test262TypedRABLengthSyntax

/-!
Project a virtual layout at the actual element width into both existing
models. Construction checks alignment and initial capacity through
InitializeTypedArrayFromArrayBuffer (§23.2.5.1.3). Subsequent Gets use
the saved receiver and a new byte-length witness. Only the live buffer
capacity changes between iterations, even when the view is invalid.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayInstances (Getter)
open TypedArrayFamily (Visits address)
open Resizable (Block)
open KeyedTable.Read (Reader Atom take word)
open IteratorResize.Read (nat)

open TypedArrays.Region (Input Constructed Checked Extent)
open TypedArrayBrands (Observation enter number)
open TypedArrayStates (target inherited_getter)
open TypedArrayFamily (projection holder_node own_key)
open TypedGetter (Returned)

structure Shape where
  offset : Nat
  fixed : Option Nat
  deriving Repr, Lean.ToExpr

def Shape.layout (s : Shape) (e : Element) : Layout := ⟨e,s.offset,s.fixed⟩
def Shape.aligned (s : Shape) (w n : Nat) : Bool :=
  decide (s.offset % w = 0) && decide (s.offset + s.fixed.getD 0*w ≤ n)

def Shape.input (s : Shape) (e : Element) (n : Nat) (fixedBuffer : Bool) (i : ObjectId) :
    Input Unit :=
  ⟨e,i,fixedBuffer,fun h => (.ok s.offset,h),
    s.fixed.map (fun k h => (.ok k,h)),fun _ => .live n⟩

theorem explicit {o w n k : Nat} {e : Element} (same : w = e.bytes)
    (ok : (Shape.mk o (some k)).aligned w n = true) (f : Bool) (i j : ObjectId) :
    Constructed ((Shape.mk o (some k)).input e n f i) j ()
      (.ok ⟨j,⟨e,i,o,some k⟩,.live n⟩,()) := by
  subst w
  obtain ⟨start,bound⟩ := Bool.and_eq_true_iff.mp ok
  exact .aligned (start:=o) rfl (of_decide_eq_true start)
    (.supplied rfl rfl (.success rfl (.explicit (of_decide_eq_true bound))))

def Created (s : Shape) (e : Element) (n : Nat) :=
  Constructed (s.input e n false bufferId) targetId ()
    (.ok ((s.layout e).record (.live n)),())

theorem created {s : Shape} {n : Nat} {e : Element} (ok : s.aligned e.bytes n = true) :
    Created s e n := by
  cases s with
  | mk o count =>
    cases count with
    | some k => exact explicit rfl ok false _ _
    | none =>
      obtain ⟨start,bound⟩ := Bool.and_eq_true_iff.mp ok
      have h : o+0*e.bytes ≤ n := of_decide_eq_true bound
      rw [Nat.zero_mul,Nat.add_zero] at h
      exact .aligned (start:=o) rfl (of_decide_eq_true start)
        (.omitted rfl (.success rfl (.auto rfl h)))

def Shape.outside (s : Shape) (w n : Nat) : Bool :=
  decide (n < s.offset ∨ n < match s.fixed with
    | some k => s.offset + k*w
    | none => n)

def Shape.length (s : Shape) (w n : Nat) : Option Nat := do
  guard (!s.outside w n)
  return s.fixed.getD ((n-s.offset)/w)

def Shape.read (s : Shape) (w n : Nat) : Getter → Option Nat
  | .length => some ((s.length w n).getD 0)
  | .byteLength => some ((s.length w n).getD 0*w)
  | .byteOffset => some (if s.outside w n then 0 else s.offset)
  | _ => none

theorem backing (s : Shape) (e : Element) (n : Nat) :
    Returned (s.layout e) (.live n) .buffer (.object bufferId) :=
  inherited_getter (result:=.returned (.object _)) rfl

theorem read {s : Shape} {e : Element} {n k : Nat} {g : Getter}
    (ok : s.read e.bytes n g = some k) :
    Returned (s.layout e) (.live n) g (number k) := by
  apply inherited_getter (result:=.returned (number k))
  cases g <;> cases ok <;> rfl

theorem atEnd (o : Nat) (e : Element) :
    let w := e.bytes
    (Shape.mk o none).read w o .length = some 0 ∧
    (Shape.mk o none).read w o .byteOffset = some o := by
  have valid : (Shape.mk o none).outside e.bytes o = false :=
    decide_eq_false (show ¬(o < o ∨ o < o) from fun h => h.elim (Nat.lt_irrefl o) (Nat.lt_irrefl o))
  dsimp only [Shape.read,Shape.length]
  rw [valid,Nat.sub_self,Nat.zero_div]
  exact ⟨rfl,rfl⟩

theorem below {o n : Nat} (small : n < o) (w : Nat) (count : Option Nat) :
    (Shape.mk o count).read w n .length = some 0 ∧
    (Shape.mk o count).read w n .byteOffset = some 0 := by
  have gone : (Shape.mk o count).outside w n = true := decide_eq_true (Or.inl small)
  dsimp only [Shape.read,Shape.length]
  rw [gone]
  exact ⟨rfl,rfl⟩

def InstanceWidth (e : Element) :=
  let h := projection e .prototype (.named "BYTES_PER_ELEMENT")
  ∀ fn : Calls Unit, Get fn h (address .prototype e) (key "BYTES_PER_ELEMENT") target 1
    (.normal (number e.bytes),h)

theorem instanceWidth (e : Element) : InstanceWidth e := by
  intro fn
  refine ⟨_,.own (holder_node e .prototype (.named "BYTES_PER_ELEMENT")) ?_,
    .data (w:=false) (e:=false) (c:=false)⟩
  exact own_key _ _ _
end JsProof.Test262.TypedRABLength
