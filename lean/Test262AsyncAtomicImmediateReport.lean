import Test262AsyncAtomicImmediateDrain

/-!
Perform the assertion reaction and the two-branch $DONE subscription. For any
nonempty input, a mismatch is reported as an error and cannot count as success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicImmediate
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

structure Assertion where
  index : Nat
  expected : Datum
  deriving Lean.ToExpr, Repr

def atIndex : List Datum → Nat → Option Datum
  | [],_ => none
  | x::_,0 => some x
  | _::xs,i+1 => atIndex xs i

inductive Selected : List Datum → Nat → Datum → Prop where
  | here : Selected (x::xs) 0 x
  | next : Selected xs i x → Selected (y::xs) (i+1) x

theorem atIndex_iff : atIndex xs i = some x ↔ Selected xs i x := by
  constructor
  · intro ok
    induction xs generalizing i with
    | nil => cases ok
    | cons _ _ ih =>
      cases i with
      | zero => cases ok; exact .here
      | succ i => exact .next (ih ok)
  · intro ok
    induction ok with
    | here => rfl
    | next _ ih => exact ih

def Assertion.check (xs : List Datum) (p : Assertion) :=
  match atIndex xs p.index with
  | none => false
  | some v => Harness.same v p.expected

def Verified (xs : List Datum) (checks : List Assertion) :=
  ∀ c ∈ checks, atIndex xs c.index = some c.expected

theorem verified_iff : checks.all (Assertion.check xs) = true ↔ Verified xs checks := by
  rw [Values.checked_all]
  constructor
  · intro all c mem
    have ok := all c mem
    rw [Assertion.check] at ok
    cases found : atIndex xs c.index <;> rw [found] at ok
    · cases ok
    · exact congrArg some ((Harness.same_iff _ _).mp ok)
  · intro all c mem
    rw [Assertion.check,all c mem]
    exact (Harness.same_iff _ _).mpr rfl

def asserted (xs : List Datum) (checks : List Assertion) : Async.Outcome :=
  if checks.all (Assertion.check xs) then unitResult else failedResult

theorem asserted_iff : asserted xs checks = unitResult ↔ Verified xs checks := by
  rw [asserted,← verified_iff]
  cases checks.all (Assertion.check xs)
  · exact ⟨fun h => (by cases h),fun h => (by cases h)⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

def examine (s : Ledger) (xs : List Datum) (checks : List Assertion) : Option Ledger := do
  let (.examine,.fulfilled (.object 0))::tail := s.queue | none
  (shift s tail).settle 1 (asserted xs checks)

structure ResultLog where
  ledger : Ledger
  reports : List Async.Outcome

/-- The same function is passed as the fulfillment and rejection reaction.
The report retains which argument reached it. The harness returns undefined. -/
def signal (s : Ledger) : Option ResultLog := do
  let (.signal,r)::tail := s.queue | none
  let final ← (shift s tail).settle 2 unitResult
  pure ⟨final,[r]⟩

def perform (xs : List Datum) (checks : List Assertion) : Option ResultLog := do
  let (s,vs) ← aggregate xs
  let t ← examine s vs checks
  signal t

structure Delivered (xs : List Datum) (checks : List Assertion) (out : ResultLog) : Prop where
  once : out.reports = [asserted xs checks]
  first : out.ledger.lookup 0 = some (.settled arrayResult)
  second : out.ledger.lookup 1 = some (.settled (asserted xs checks))
  last : out.ledger.lookup 2 = some (.settled unitResult)
  empty : out.ledger.queue = []
  clean : out.ledger.unhandled = []

theorem Collected.sends (ok : Collected s) (xs : List Datum) (checks : List Assertion) :
    ∃ t out, examine s xs checks = some t ∧ signal t = some out ∧ Delivered xs checks out := by
  let r := asserted xs checks
  let u := shift s []
  let t := u.notify 1 [.signal] r
  let k := shift t []
  let final := k.notify 2 [] unitResult
  have emit : r.supported = true := by
    rw [show r = asserted xs checks from rfl,asserted]
    split <;> rfl
  have first : t.lookup 0 = some (.settled arrayResult) :=
    (u.notify_preserves 1 0 _ _ (by decide)).trans ok.first
  have second : t.lookup 1 = some (.settled r) := u.put_here _ _
  have last : k.lookup 2 = some (.pending []) :=
    (u.notify_preserves 1 2 [.signal] r (by decide)).trans ok.last
  refine ⟨t,⟨final,[r]⟩,?_,?_,rfl,?_,?_,k.put_here _ _,rfl,?_⟩
  · rw [examine,ok.fifo]
    exact Async.State.settle_pending (s := u) ok.second _ emit
  · exact repack (Async.State.settle_pending last unitResult rfl) rfl
  · exact (k.notify_preserves 2 0 _ _ (by decide)).trans first
  · exact (k.notify_preserves 2 1 _ _ (by decide)).trans second
  · change (if r.isRejection && false then 1 :: s.unhandled else s.unhandled) = []
    rw [Bool.and_false]
    exact ok.clean

theorem perform_total {xs : List Datum} (used : xs.isEmpty = false) (checks : List Assertion) :
    ∃ out, perform xs checks = some out ∧ Delivered xs checks out := by
  obtain ⟨s,ready,stage⟩ := aggregate_order used
  obtain ⟨_,out,inspected,sent,done⟩ := stage.sends xs checks
  exact ⟨out,repack ready (repack inspected sent),done⟩

theorem delivered (ok : perform xs checks = some out) : Delivered xs checks out := by
  obtain ⟨_,agg,_⟩ := unpack ok
  obtain ⟨_,start,_⟩ := unpack agg
  obtain ⟨_,done,finished⟩ := perform_total (launched start).inputs checks
  rw [done] at ok
  cases ok
  exact finished

theorem Delivered.once_iff (ok : Delivered xs checks out) :
    out.reports = [unitResult] ↔ Verified xs checks := by
  rw [ok.once,← asserted_iff]
  exact ⟨fun eq => (List.cons.inj eq).1,fun eq => by rw [eq]⟩

end JsProof.Test262.AsyncAtomicImmediate
