import Test262AtomicAgent
import Test262AsyncPromise

/-!
Model the two possible observation points of each native report promise. Delay in the helper can insert private polling jobs before the eventual successful report. This trace projects them out.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished Body Summary Executed)
open Async (Outcome)

inductive Work where
  | broadcast | counter | yielded | load | enter
  | resume | adopt | forward | done
  deriving Repr, DecidableEq

abbrev Ledger := Async.State Work
abbrev Job := Async.Job Work

def value (x : Datum) : Outcome := .fulfilled (.scalar x)
def unit := value .undef
def message (x : Text) := value (.text x)

def append (s : Ledger) (jobs : List Job) : Ledger :=
  {s with queue := s.queue ++ jobs}

def queue (s : Ledger) (jobs : List Job) : Ledger := {s with queue := jobs}

/-- In the fast case the fresh report promise is fulfilled before
Await subscribes. Otherwise its resolution can only enqueue a resumption
after work already queued when the callback returns. -/
def suspend (ready : Bool) (s : Ledger) (arg : Datum) (tag : Work)
    (posted : List Job) : Option Ledger := do
  if ready then
    let t ← s.alloc.settle s.fresh (value arg)
    let u ← t.subscribe s.fresh tag
    pure (append u posted)
  else
    let t ← s.alloc.subscribe s.fresh tag
    (append t posted).settle s.fresh (value arg)

def offered (s : Ledger) (arg : Datum) := s.alloc.notify s.fresh [] (value arg)

def order (ready : Bool) (old : List Job) (event : Job) (posted : List Job) :=
  if ready then (old ++ [event]) ++ posted else (old ++ posted) ++ [event]

structure Frame (s t : Ledger) : Prop where
  fresh : t.fresh = s.fresh + 1
  old : ∀ k, k < s.fresh → t.lookup k = s.lookup k
  clean : t.unhandled = []

theorem suspend_total (ready : Bool) (s : Ledger) (clean : s.unhandled = [])
    (arg : Datum) (tag : Work) (posted : List Job) :
    ∃ t, suspend ready s arg tag posted = some t ∧ Frame s t ∧
      t.lookup s.fresh = some (.settled (value arg)) ∧
      t.queue = order ready s.queue (tag,value arg) posted := by
  cases ready with
  | true =>
    let p := offered s arg
    have hit : p.lookup s.fresh = some (.settled (value arg)) := s.alloc.put_here _ _
    refine ⟨_,repack (Async.State.settle_pending s.allocated (value arg) rfl)
      (repack (Async.State.subscribe_settled hit tag) rfl),⟨rfl,?_,?_⟩,hit,?_⟩
    · intro k prior
      exact (s.alloc.notify_preserves s.fresh k [] (value arg) (Nat.ne_of_gt prior)).trans (s.alloc_preserves _ prior)
    · change s.unhandled.erase s.fresh = []
      rw [clean]; rfl
    · change (s.queue ++ [] ++ [(tag,value arg)]) ++ posted = _
      rw [List.append_nil]; rfl
  | false =>
    let t := append (s.alloc.put s.fresh (.pending [tag])) posted
    have hit : t.lookup s.fresh = some (.pending [tag]) := s.alloc.put_here _ _
    refine ⟨_,repack (Async.State.subscribe_pending s.allocated tag)
      (Async.State.settle_pending hit (value arg) rfl),⟨rfl,?_,clean⟩,t.put_here _ _,rfl⟩
    intro k prior
    exact (t.notify_preserves s.fresh k [tag] (value arg) (Nat.ne_of_gt prior)).trans
      ((s.alloc.put_other _ _ _ (Nat.ne_of_gt prior)).trans (s.alloc_preserves _ prior))

def pop (s : Ledger) (tag : Work) (arg : Outcome) : Option Ledger := do
  let (k,r)::tail := s.queue | none
  guard (k = tag ∧ r = arg)
  pure (queue s tail)

theorem popped {s : Ledger} (seen : s.queue = (tag,arg)::tail) :
    pop s tag arg = some (queue s tail) := by
  rw [pop,seen]
  dsimp only
  rw [guard,ite_eq_left (And.intro rfl rfl)]
  rfl

end JsProof.Test262.AsyncAtomicAgent
