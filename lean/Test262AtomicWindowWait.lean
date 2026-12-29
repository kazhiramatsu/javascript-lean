import Test262AtomicWindowMemory

/-!
Separate the one unnotified finite wait governed by ECMA-262 2023 from all the mismatches. A missing timeout becomes infinity in the loop and can never cause the asserted mismatch by expiring.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWindow
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (inspected)
open AtomicViews (Generator span layout indexOf)
open AtomicSuspend (finish2023 mismatch timed)
open AtomicImmediate (choose omitted)
open AtomicViews (History fill)
open AtomicNotify (Waiter)

def cell (little : Bool) (i : Nat) (h : Bytes) :=
  fmt.interpret ((lane little i).read h)

structure Opened (little : Bool) (h : Bytes) (a : Nat) (q : List Waiter) : Prop where
  first : Serial fmt (lane little 0) (opening little h) h (initial little h)
  index : AtomicAccess.access .wait ⟨some (layout .int32 true),true⟩
      (indexOf .posZero) () = (.ok ⟨layout .int32 true,0,32⟩,())
  aResult : finish2023 a q 0 (cell little 0 (initial little h)) .zero = some (timed,q)
  bResult : choose 37 (cell little 0 (initial little h)) .zero = some .mismatch

theorem opened (little : Bool) (h : Bytes) (fresh : Waiter.blocking a ∉ q) :
    Opened little h a q := by
  obtain ⟨seq,seen⟩ := start little h
  have zero : cell little 0 (initial little h) = 0 := by rw [cell,seen]; rfl
  exact ⟨seq,rfl,by rw [zero]; exact AtomicSuspend.noNotify .zero 0 0 fresh,
    by rw [zero]; rfl⟩

structure Iteration (little : Bool) (g : Generator) (h : Bytes) (log : Events) : Prop where
  resetAll : History .int32 little h (writes (List.range 20)) (reset little h)
  twice : Twice g log
  accesses : Serial fmt (lane little g.index) pair (reset little h) (update little g h)
  physical : (lane little g.index).start = (address g).offset
  seen : cell little g.index (update little g h) = 37
  noDuration : ∀ ctx, AtomicImmediate.coerce ctx .omitted = some ([],.infinity)
  reply : choose 0 (cell little g.index (update little g h)) .infinity = some .mismatch

theorem iteration (little : Bool) (g : Generator) (h : Bytes) (log : Events) :
    Iteration little g h log := by
  have seen : cell little g.index (update little g h) = 37 := by
    rw [cell,(stored little g h).2]
    rfl
  exact ⟨clears little _ AtomicViews.full_range _,both_accesses g log,(stored little g h).1,
    rfl,seen,omitted,by rw [seen]; rfl⟩

def advance (log : Events) (g : Generator) := (log ++ trace g) ++ trace g

def visit (little : Bool) : Bytes → List Generator → Bytes
  | h,[] => h
  | h,g::gs => visit little (update little g h) gs

inductive Loop (little : Bool) :
    Bytes → Events → List Generator → List Text → Bytes → Events → Prop where
  | nil : Loop little h log [] [] h log
  | cons : Iteration little g h log →
    Loop little (update little g h) (advance log g) gs ys k finalLog →
    Loop little h log (g::gs) (mismatch::ys) k finalLog

theorem loop (little : Bool) (h : Bytes) (log : Events) (gs : List Generator) :
    Loop little h log gs (gs.map (fun _ => mismatch)) (visit little h gs)
      (gs.foldl advance log) := by
  induction gs generalizing h log with
  | nil => exact .nil
  | cons g gs ih => exact .cons (iteration little g h log) (ih _ _)

theorem Loop.determined (ok : Loop little h log gs readings k calls) :
    readings = gs.map (fun _ => mismatch) ∧ k = visit little h gs ∧ calls = gs.foldl advance log := by
  induction ok with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons _ _ ih => exact ⟨congrArg (List.cons mismatch) ih.1,ih.2⟩

theorem Loop.outside (ok : Loop little h log gs readings k calls) (b : Span)
    (away : ∀ i, i < 20 → (lane little i).Apart b) :
    b.read k = b.read h := by
  induction ok with
  | nil => rfl
  | @cons g h _ _ _ _ _ _ _ ih =>
    have frame := ((lane little g.index).stores 37 (reset little h)).framed (away _ g.bound)
    exact ih.trans (frame.trans (clear_frame _ _ _ _
      (fun i member => away i (AtomicViews.full_range i member))))

end JsProof.Test262.AtomicWindow
