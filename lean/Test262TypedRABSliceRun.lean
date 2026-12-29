import Test262TypedRABSliceRead
import Test262TypedRABSliceObserve

/-!
Each invocation gets the exact post-resize contents of the previous
step. Resetting the per-call phase marker retains the same receiver
and valueOf function in the conversion heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Window (Request Method Span Prepared)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region owner extent)
open IteratorResizeCallback (State Memory cells normalize emitted)
open IteratorSearch (Edit start update argument)
open ArrayEdit (relative)
open ArraySearch (truncate)

open TypedArrays.Window (Refreshed FreshCopy cloneFresh)
open TypedArrays.Transfer (lane)
open TypedRABWindow (Choice Output Equal Compared)
open TypedSpeciesDefault (fresh fresh_length)
open TypedRABCallback (Creates creates choose validated)
open TypedRABSpan (Side Effect)
open IteratorResizeSlice (seed Stored)

def Piece.view (p : Piece) := IteratorSearch.view p.fixed p.size
def Piece.buffer (p : Piece) := seed p.size p.writes

def Piece.span (p : Piece) (s : Buffer) (q : Query) :=
  TypedRABSpan.cut .slice p.view.count (cells p.view s) p.edit q.args

def Piece.accept (p : Piece) (s : Buffer) (q : Query) (big : Bool) :=
  accepts p.view (p.span s q) (s.after p.edit.size) big q.want

def Piece.check (p : Piece) (s : Buffer) : List Query → Bool
  | [] => decide (s.size = p.finalSize)
  | q::qs =>
    (p.view.length s.size).isSome && p.accept s q false && p.accept s q true &&
      p.check (s.after p.edit.size) qs

def Piece.verify (p : Piece) :=
  decide (p.size ≤ 8 ∧ p.writes ≤ p.size ∧ p.edit.size ≤ 8) &&
    !p.checks.isEmpty && p.check p.buffer p.checks

def continueAt (h : Memory) : Memory :=
  {h with extra:={h.extra with resized:=false}}

inductive Steps (p : Piece) (e : Element) (le : Bool) :
    Buffer → Block → List Query → Prop where
  | done : b.size = p.finalSize*e.bytes → Steps p e le s b []
  | next :
    Image e le s b →
    validated (p.view.record e b) = .normal (p.view.record e b) →
    Effect .slice p.view s q.args p.edit e le b t →
    Observed p.view (p.span s q) e le b t q.want →
    continueAt (update start) = start →
    Steps p e le (s.after p.edit.size) t qs →
    Steps p e le s b (q::qs)

variable {p : Piece} {s : Buffer} {b : Block} {qs : List Query}
  {e : Element} {le : Bool}

theorem steps (image : Image e le s b) (small : p.edit.size ≤ 8)
    (ok : p.check s qs = true) : Steps p e le s b qs := by
  induction qs generalizing s b with
  | nil =>
    have size := of_decide_eq_true ok
    exact .done (image.size.trans (congrArg (· * e.bytes) size))
  | cons q qs ih =>
    obtain ⟨a,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,big⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨live,num⟩ := Bool.and_eq_true_iff.mp a
    have size : ∃ n, (p.view.record e b).length = some n := by
      rw [IteratorResize.measured image]
      cases eq : p.view.length s.size with
      | none => rw [eq] at live;cases live
      | some n => exact ⟨n,rfl⟩
    obtain ⟨_,got⟩ := size
    obtain ⟨t,run⟩ := TypedRABSpan.transition (r:=p.view) (a:=p.edit)
      (m:=.slice) image small (fun _ => live) q.args
    have matchesResult : p.accept s q (format e).big = true := by
      cases (format e).big
      · exact num
      · exact big
    exact .next image (TypedSpeciesDefault.valid_result got) run
      (observed run.memory matchesResult b) rfl (ih run.memory tail)

structure Execution (p : Piece) (e : Element) (le : Bool) (b : Block) : Prop where
  initial : (p.view.view e).offset % e.bytes = 0 ∧ (p.view.view e).Fits (p.size*e.bytes)
  writes : Stored e le p.size p.writes b
  image : Image e le p.buffer b
  calls : p.checks ≠ [] ∧ Steps p e le p.buffer b p.checks

def Ran (p : Piece) (le : Bool) (e : Element) := ∃ b, Execution p e le b

theorem called (ok : p.verify = true) (le : Bool) (e : Element) : Ran p le e := by
  obtain ⟨a,calls⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨limits,nonempty⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨small,target,resize⟩ := of_decide_eq_true limits
  obtain ⟨b,writes,image⟩ := IteratorResizeSlice.seeded target small e le
  refine ⟨b,?_,writes,image,?_,steps image resize calls⟩
  · apply IteratorResize.construct
    rw [Piece.view,IteratorSearch.view]
    cases p.fixed <;> simp only [Region.endPos,Bool.false_eq_true,ite_false,ite_true,
      Option.getD_none,Option.getD_some,Nat.zero_add,Nat.le_refl,Nat.zero_le]
  · intro empty
    rw [empty] at nonempty;cases nonempty
end JsProof.Test262.TypedRABSlice
