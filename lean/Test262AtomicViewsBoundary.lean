import Test262AtomicViewsHistory
import Test262AtomicViewsIndices

/-!
Each helper application performs twenty ordinary stores, one atomic store
and one checked atomic operation at the generated index. The resulting word
comparison is independent of the earlier contents, including the previous iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

def fill (x : Scalar) (slots : List Nat) : List Instruction :=
  slots.map fun i => .shared i (.write false x) .discard

theorem filled (converted : AtomicCell.integer (format e) x = some 0)
    (little : Bool) (slots : List Nat) (ok : ∀ i ∈ slots, i < 20) (h : Bytes) :
    ∃ t, History e little h (fill x slots) t := by
  induction slots generalizing h with
  | nil => exact ⟨_,.nil⟩
  | cons i items ih =>
    let r : Reply := ⟨.write,0,residue (format e).width 0⟩
    let a := span e little i
    let first := memory h a (.write false x) r
    obtain ⟨t,tail⟩ := ih (fun j mem => ok j (.tail i mem)) (first.commit a h)
    exact ⟨t,.cons (.shared (ok i (.head _)) (.write converted) True.intro) tail⟩

structure Boundary where
  clear : Scalar
  stored : Scalar
  op : Step
  expected : Scalar
  message : Text
  deriving Lean.ToExpr, Repr

def Boundary.probe (b : Boundary) (e : Element) : Option Reply := do
  guard (AtomicCell.integer (format e) b.clear = some 0)
  let n ← AtomicCell.integer (format e) b.stored
  let r ← AtomicCell.transfer (format e) (residue (format e).width n) b.op
  guard (AtomicCell.expected (format e) r.result b.expected)
  pure r

structure Verified (b : Boundary) (e : Element) (r : Reply) : Prop where
  clear : AtomicCell.integer (format e) b.clear = some 0
  checked : ∃ n, AtomicCell.integer (format e) b.stored = some n ∧
    Transfer (format e) (residue (format e).width n) b.op r ∧
    (format e).box r.result = b.expected.value

theorem verified {b : Boundary} (ok : b.probe e = some r) : Verified b e r := by
  obtain ⟨_,clear,rest⟩ := unpack ok
  obtain ⟨n,stored,rest⟩ := unpack rest
  obtain ⟨_,step,rest⟩ := unpack rest
  obtain ⟨_,checked,last⟩ := unpack rest
  cases last
  rw [guard] at clear checked
  split at clear
  next zero =>
    split at checked
    next same =>
      exact ⟨zero,n,stored,AtomicCell.transfer_iff.mp step,AtomicCell.expected_sound same⟩
    next => cases checked
  next => cases clear

def Boundary.iteration (b : Boundary) (g : Generator) :=
  fill b.clear (List.range 20) ++
    [.shared g.index (.write true b.stored) .discard,
     .shared g.index b.op (.literal b.expected b.message)]

def Boundary.body (b : Boundary) : List Generator → List Instruction
  | [] => []
  | g::gs => b.iteration g ++ b.body gs

theorem full_range : ∀ i ∈ List.range 20, i < 20 := by
  have all : (List.range 20).all (fun i => decide (i < 20)) = true := rfl
  exact fun i mem => of_decide_eq_true ((Values.checked_all _ _).mp all i mem)

theorem Verified.iteration (ok : Verified b e r) (g : Generator) (little : Bool) (h : Bytes) :
    ∃ t, History e little h (b.iteration g) t := by
  obtain ⟨k,reset⟩ := filled ok.clear little (List.range 20)
    full_range h
  obtain ⟨n,stored,step,checked⟩ := ok.checked
  let a := span e little g.index
  let written : Reply := ⟨.write,n,residue (format e).width n⟩
  let first := memory k a (.write true b.stored) written
  have good : first.Checked (format e) := ⟨.write stored,rfl⟩
  have seen : a.read (first.commit a k) = residue (format e).width n :=
    Record.observes good (widths e little g.index).1 rfl
  rw [← seen] at step
  exact ⟨_,reset.append (.cons (.shared g.bound (.write stored) True.intro)
    (.cons (.shared g.bound step checked) .nil))⟩

theorem Verified.loop (ok : Verified b e r) (little : Bool) (gs : List Generator) (h : Bytes) :
    ∃ t, History e little h (b.body gs) t := by
  induction gs generalizing h with
  | nil => exact ⟨_,.nil⟩
  | cons g gs ih =>
    obtain ⟨k,head⟩ := ok.iteration g little h
    obtain ⟨t,tail⟩ := ih k
    exact ⟨t,head.append tail⟩

end JsProof.Test262.AtomicViews
