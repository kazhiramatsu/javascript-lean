import Test262AsyncAtomicBoundaryParent

/-!
asyncHelpers.js calls $DONE() after fulfillment and $DONE(error) after rejection. The two branches have different arities and the ignored then-result is always fulfilled by a successful harness call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicBoundary
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicViews (Generator Shape span History Instruction Boundary Accessed memory)
open Objects.TypedArrays (Element Witness)
open TypedArrayResize (format)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicImmediate (Answer)
open AsyncAtomicAgent (Ledger unit message queue resuming present read pop popped)
open AtomicAgent (Mail Steps Finished)
open Async (Outcome)

def args : Outcome → List Async.Value
  | .fulfilled _ => []
  | .rejected error => [error]

structure Completion where
  ledger : Ledger
  calls : List (List Async.Value)

def invoke (s : Ledger) (r : Outcome) : Option Completion := do
  let t ← pop s .done r
  let u ← t.settle 2 unit
  pure ⟨u,[args r]⟩

structure Closed (s : Ledger) (r : Outcome) (out : Completion) : Prop where
  chain : ∃ t, s.settle 0 r = some t ∧ t.queue = [(.done,r)] ∧ invoke t r = some out
  calls : out.calls = [args r]
  outer : out.ledger.lookup 0 = some (.settled r)
  thenResult : out.ledger.lookup 2 = some (.settled unit)
  empty : out.ledger.queue = []
  clean : out.ledger.unhandled = []
  count : out.ledger.fresh = s.fresh

theorem closed (ok : Busy s) (r : Outcome) (allowed : r.supported = true) :
    ∃ out, Closed s r out := by
  let t := s.notify 0 [.done] r
  let k := (queue t []).notify 2 [] unit
  have last : (queue t []).lookup 2 = some (.pending []) :=
    (s.notify_preserves _ _ [.done] r (show 0 ≠ 2 from by decide)).trans ok.last
  have armed : t.queue = [(.done,r)] := by
    change s.queue ++ _ = _
    rw [ok.empty]
    rfl
  refine ⟨⟨k,[args r]⟩,⟨t,Async.State.settle_pending ok.outer r allowed,armed,
      repack (popped armed) (repack (Async.State.settle_pending last unit rfl) rfl)⟩,
      rfl,?_,(queue t []).put_here _ _,rfl,?_,rfl⟩
  · exact ((queue t []).notify_preserves _ _ [] unit (show 2 ≠ 0 from by decide)).trans
      (s.put_here _ _)
  · cases r <;> exact ok.clean

theorem Closed.unique (a : Closed s r x) (b : Closed s r y) : x = y := by
  obtain ⟨_,one,_,two⟩ := a.chain
  obtain ⟨_,one',_,two'⟩ := b.chain
  cases Option.some.inj (one.symm.trans one')
  exact Option.some.inj (two.symm.trans two')

def judged (xs checks : List Text) : Outcome :=
  if xs = checks then unit else .rejected (.testError 0)

theorem judged_supported (xs checks : List Text) : (judged xs checks).supported = true := by
  rw [judged]
  split <;> rfl

structure Consumption (flags : List Bool) (xs checks : List Text) (out : Completion) : Prop where
  trace : ∃ b bs x rest s t, flags = b::bs ∧ xs = x::rest ∧
    Started b x s ∧ Collect s bs rest t ∧ Closed t (judged xs checks) out
  observed : out.calls = [args (judged xs checks)]
  done : out.ledger.queue = []
  clean : out.ledger.unhandled = []
  supply : out.ledger.fresh = 2 + xs.length

theorem consume {flags : List Bool} {xs : List Text} (size : flags.length = xs.length)
    (used : xs ≠ []) (checks : List Text) : ∃ out, Consumption flags xs checks out := by
  cases xs with
  | nil => exact False.elim (used rfl)
  | cons x xs =>
    cases flags with
    | nil => cases size
    | cons b bs =>
      obtain ⟨s,start⟩ := launched b x
      obtain ⟨t,read,active,count⟩ := collect start.active (Nat.succ.inj size)
      obtain ⟨out,finish⟩ := closed active (judged (x::xs) checks) (judged_supported _ _)
      refine ⟨out,⟨b,bs,x,xs,s,t,rfl,rfl,start,read,finish⟩,finish.calls,
        finish.empty,finish.clean,?_⟩
      rw [finish.count,count,start.count,List.length_cons]
      rw [show 3 = 2 + 1 from rfl,Nat.add_assoc,Nat.add_comm 1]

theorem Consumption.unique (a : Consumption flags xs checks x) (b : Consumption flags xs checks y) :
    x = y := by
  obtain ⟨_,_,_,_,_,_,rfl,rfl,one,two,three⟩ := a.trace
  obtain ⟨_,_,_,_,_,_,eq,same,one',two',three'⟩ := b.trace
  cases eq
  cases same
  cases one.unique one'
  cases two.unique two'
  exact three.unique three'

theorem Consumption.success (ok : Consumption flags xs xs out) : out.calls = [[]] := by
  rw [ok.observed,judged,ite_eq_left rfl]
  rfl

theorem Consumption.rejected (ok : Consumption flags xs checks out) (bad : xs ≠ checks) :
    out.calls = [[.testError 0]] := by
  rw [ok.observed,judged,ite_eq_right bad]
  rfl

end JsProof.Test262.AsyncAtomicBoundary
