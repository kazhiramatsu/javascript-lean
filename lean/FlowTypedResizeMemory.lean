import FlowTypedStorageSetRead
import FlowTypedCtorNewData
import Test262IteratorResizeMemory

/-! Ordered initialization with concrete codecs and the backing-store
image of an arbitrary logical buffer after resizing. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedResizeComposition
open IteratorResize
open Objects.Resizable (Block)
open Objects.DataViews (Bytes)
open Objects.TypedArrays (Element)
open ForOf.Resize (scalar conversion load)
open TypedArrayResize (format)
open Flow.Linear (Code require fetch)
open DataViewFlow (Trace)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (followed required)
variable {e : Element} {le : Bool} {b : Block} {s : Buffer} {n i m : Nat} {h t : Bytes}

def Initialized (e : Element) (le : Bool) (n : Nat) : Nat → Bytes → Bytes → Prop
  | 0,h,t => h = t
  | m+1,h,t => ∃ prior, Initialized e le n m h prior ∧
    TypedStorage.Cell (span e n) (format e) le m
      (conversion e (2*m)) (.primitive (scalar e (2*m))) prior t

theorem initialized_iff : Initialized e le n m h t ↔ Fill e le n m h t := by
  induction m generalizing t with
  | zero =>
    rw [Initialized]
    constructor
    · rintro rfl; exact .empty
    · intro ok; cases ok; rfl
  | succ m ih =>
    rw [Initialized]
    constructor
    · rintro ⟨_,head,cell⟩
      exact .more (ih.mp head) (TypedStorage.cell_iff.mp cell)
    · intro ok
      cases ok with
      | more prior tail => exact ⟨_,ih.mpr prior,TypedStorage.cell_iff.mpr tail⟩

def cells (e : Element) (le : Bool) (s : Buffer) (b : Block) : Nat → Code Unit Unit
  | 0 => .done ()
  | n+1 => (cells e le s b n).bind fun _ =>
    expect (load e le n b = .primitive (scalar e (s.cell n)))

theorem cells_iff : Trace (cells e le s b n) () () () ↔
    ∀ i, i < n → load e le i b = .primitive (scalar e (s.cell i)) := by
  induction n with
  | zero => exact ⟨fun _ i h => False.elim (Nat.not_lt_zero i h),fun _ => .refl⟩
  | succ n ih =>
    rw [cells,followed,ih,expect_iff]
    constructor
    · rintro ⟨before,last⟩ i h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with eq | lt
      · cases eq; exact last
      · exact before i lt
    · intro ok
      exact ⟨fun i lt => ok i (Nat.lt_succ_of_lt lt),ok n (Nat.lt_succ_self _)⟩

def snapshot (e : Element) (le : Bool) (s : Buffer) (b : Block) : Code Unit Unit :=
  require (s.size ≤ 8) <| require (b.size = s.size*e.bytes) <|
  require (b.maximum = 8*e.bytes) <| cells e le s b s.size

theorem snapshot_iff : Trace (snapshot e le s b) () () () ↔ Image e le s b := by
  rw [snapshot,required,required,required,cells_iff]
  exact ⟨fun ⟨bound,size,max,all⟩ => ⟨bound,size,max,all⟩,
    fun ok => ⟨ok.bound,ok.size,ok.max,ok.atIndex⟩⟩

end JsProof.Test262.TypedResizeComposition
