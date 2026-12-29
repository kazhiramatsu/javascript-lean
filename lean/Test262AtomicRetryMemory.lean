import Test262AtomicRetryCounter

/-!
A single byte-addressed store for startup counts and all waiter reads. The latter may choose the same address or different ones. Every read sees zero in the absence of overlapping writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRetry
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AsyncAtomicPair (Agent)
open AtomicWaitGate (Layout)

variable {α : Type}

/-- Projection of an SC execution to waiter reads and readiness operations.
The scheduler chooses interleaving and preserves each side's order. -/
inductive Weave : List α → List Record → List (Sum α Record) → Prop where
  | nil : Weave [] [] []
  | enter : Weave xs ys rest → Weave (x::xs) ys (.inl x::rest)
  | count : Weave xs ys rest → Weave xs (y::ys) (.inr y::rest)

structure Cells (v : View) (α : Type) where
  word : α → Span
  count : Span
  width : count.width = v.format.width
  aligned : ∀ x, (word x).width = v.format.width
  separate : ∀ x, count.Apart (word x)

variable {v : View}

def Clear (b : Cells v α) (h : Bytes) := ∀ x, (b.word x).read h = 0

inductive Joint (b : Cells v α) : List (Sum α Record) → Bytes → Bytes → Prop where
  | nil : Joint b [] h h
  | enter : (b.word x).read h = 0 → (inspected v.layout 0).Checked v.format →
      (inspected v.layout 0).call.step.atomic = true →
      Joint b rest ((inspected v.layout 0).commit (b.word x) h) t →
      Joint b (.inl x::rest) h t
  | count : b.count.read h = y.prior → y.Checked v.format →
      y.call.step.atomic = true → Joint b rest (y.commit b.count h) t →
      Joint b (.inr y::rest) h t

theorem Joint.unique (ok : Joint b actions h t) (other : Joint b actions h u) : t = u := by
  induction ok generalizing u with
  | nil => cases other; rfl
  | enter _ _ _ _ ih | count _ _ _ _ ih => cases other; exact ih (by assumption)

theorem Weave.commit (b : Cells v α) (weave : Weave xs rs actions)
    (memory : Serial v.format b.count rs h t)
    (ordered : AtomicAgent.Ordered rs) (clear : Clear b h) :
    Joint b actions h t ∧ Clear b t := by
  induction weave generalizing h with
  | nil => cases memory; exact ⟨.nil,clear⟩
  | enter _ ih =>
    obtain ⟨run,post⟩ := ih memory ordered clear
    exact ⟨.enter (clear _) ⟨.read,rfl⟩ rfl run,post⟩
  | @count _ _ _ y _ ih =>
    cases memory with
    | cons prior valid tail =>
      obtain ⟨run,post⟩ := ih tail ordered.tail
        (fun x => (y.framed h (b.separate x)).trans (clear x))
      exact ⟨.count prior valid (ordered _ (.head _)) run,post⟩

theorem Weave.physical (b : Cells v α) (weave : Weave xs rs actions)
    (reads : Ready v total 0 rs) (size : total ≤ 4) :
    ∃ t, Joint b actions zeros t ∧ Clear b t ∧ b.count.read t = total := by
  have empty : b.count.read zeros = 0 := Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  obtain ⟨t,serial,count⟩ := reads.serial size b.count b.width empty
  obtain ⟨run,post⟩ := weave.commit b serial reads.ordered
    (fun _ => Objects.DataViews.pack_zero (fun _ => rfl) _ _ _)
  exact ⟨t,run,post,count⟩

def loadFirst (xs : List α) (rs : List Record) : List (Sum α Record) :=
  rs.map Sum.inr ++ xs.map Sum.inl

theorem load_first (xs : List α) (rs : List Record) : Weave xs rs (loadFirst xs rs) := by
  induction rs with
  | nil =>
    induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact .enter ih
  | cons _ _ ih => exact .count ih

end JsProof.Test262.AtomicRetry
