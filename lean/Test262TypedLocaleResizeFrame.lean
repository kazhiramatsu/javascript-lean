import Test262TypedLocaleResizeString

/-!
Record one internal length for the outer iteration. Each integer-indexed
Get consults the current block. The replacement method calls resize once,
on the transition from one successful Invoke to two. A missing cell does
not count as a call. Unreachable external state is projected away.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedArrays.Locale (Ran from_pieces)
open ArrayJoin (render Picks)
open TypedLocaleFormat.Literal (ReadsSeparator reads textValue)
open IteratorResizeCallback (emitted atIndex cells concrete projected)
open Resizable (Block)

structure Plan where
  region : Region
  initial : Buffer
  resize : Option Nat

def Plan.ready (p : Plan) := p.resize.getD 0 ≤ 8

def Plan.current (p : Plan) (seen : Nat) : Buffer :=
  match p.resize with
  | none => p.initial
  | some n => if 2 ≤ seen then p.initial.after n else p.initial

def Plan.physical (p : Plan) (e : Element) (b : Block) (seen : Nat) : Block :=
  match p.resize with
  | none => b
  | some n => if 2 ≤ seen then (Resizable.resize 0 b (n*e.bytes) true).2 else b

variable {p : Plan} {e : Element} {le : Bool} {b : Block} {n : Nat}

theorem image_at (image : Image e le p.initial b) (ready : p.ready) (seen : Nat) :
    Image e le (p.current seen) (p.physical e b seen) := by
  unfold Plan.current Plan.physical
  cases eq : p.resize with
  | none => exact image
  | some n =>
    dsimp only
    by_cases h : 2 ≤ seen
    · unfold Plan.ready at ready
      rw [eq] at ready
      obtain ⟨last,changed,fresh⟩ := image.change (n:=n) ready
      rw [ite_eq_left h,ite_eq_left h,Resizable.resize_iff.mpr changed]
      exact fresh
    · rw [ite_eq_right h,ite_eq_right h]
      exact image

def countDown (seen : Nat) := (2 : Int) - seen

theorem trigger (seen : Nat) :
    countDown (seen+1) = countDown seen - 1 ∧ (countDown (seen+1) = 0 ↔ seen = 1) := by
  refine ⟨?_,?_⟩
  · unfold countDown
    rw [Int.natCast_add,Int.natCast_one,Int.sub_sub]
  · unfold countDown
    rw [Int.sub_eq_zero]
    constructor
    · intro eq
      exact Nat.succ.inj ((Int.ofNat_inj.mp eq).symm)
    · intro eq;rw [eq];rfl

structure OneResize (p : Plan) (e : Element) (le : Bool) (b : Block) (n : Nat) : Prop where
  before : p.physical e b 0 = b ∧ p.physical e b 1 = b
  call : Resizable.Resize 0 b (n*e.bytes) true (true,p.physical e b 2)
  live : Image e le (p.initial.after n) (p.physical e b 2)
  once : ∀ seen, 2 ≤ seen → p.physical e b seen = p.physical e b 2

theorem single (image : Image e le p.initial b) (ready : p.ready) (r : p.resize = some n) :
    OneResize p e le b n := by
  unfold Plan.ready at ready
  rw [r] at ready
  obtain ⟨last,changed,fresh⟩ := image.change (n:=n) ready
  have h : p.physical e b 2 = last := by
    rw [Plan.physical,r]
    change (Resizable.resize 0 b (n*e.bytes) true).2 = _
    rw [Resizable.resize_iff.mpr changed]
  refine ⟨?_,h.symm ▸ changed,?_,?_⟩
  · unfold Plan.physical;rw [r];exact ⟨rfl,rfl⟩
  · rw [h];exact fresh
  · intro seen bound
    unfold Plan.physical
    rw [r]
    dsimp only
    rw [ite_eq_left bound]
    rfl

def inspect (p : Plan) (i seen : Nat) : Cell :=
  let s := p.current seen
  if i < cells p.region s then some (s.cell (p.region.offset+i)) else none

theorem value_at (image : Image e le p.initial b) (ready : p.ready) (i seen : Nat) :
    concrete p.region e le (p.physical e b seen) i =
      (inspect p i seen).map (emitted (format e).big) := by
  rw [projected (image_at image ready seen),atIndex,inspect]
  dsimp only
  split <;> rfl
end JsProof.Test262.TypedLocaleResize
