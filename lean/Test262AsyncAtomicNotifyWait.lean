import Test262AsyncAtomicNotifyDrain

/-!
Only the successful, infinite-deadline branch is admitted. The same zeroed cell is inspected by every call. The query's expected value, callbacks, timeout and actual memory comparison are checked before any waiter can be enqueued.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicNotify
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

open AtomicNotify (Effect Waiter)
open AsyncAtomicImmediate (Work Ledger Job reserved arrayResult unitResult failedResult entry
  sequence Pending listen Ready During Collected collect shift Assertion Verified asserted
  asserted_iff ResultLog signal Delivered)

open AtomicImmediate (coerce compared Dispatch)
open AtomicCell (firstIndex)

/-- Index zero makes the byte indices coincide for both supported formats,
including the literal factor 4 in the ES2025 DoWait algorithm. -/
def accepted (env : Environment) (q : Query) : Bool :=
  admitted env.layout &&
    match AtomicCell.integer (fmt env.layout) q.expected, coerce env.defs q.timeout with
    | some n,some (_, .infinity) => decide (compared env.layout n =
      (inspected env.layout 0).reply.result)
    | _,_ => false

structure Waits (env : Environment) (q : Query) : Prop where
  valid : admitted env.layout = true
  branch : ∃ n events, AtomicCell.integer (fmt env.layout) q.expected = some n ∧
    coerce env.defs q.timeout = some (events,.infinity) ∧
    compared env.layout n = (fmt env.layout).interpret 0

theorem waits_iff : accepted env q = true ↔ Waits env q := by
  rw [accepted,Bool.and_eq_true]
  constructor
  · rintro ⟨valid,checked⟩
    split at checked
    next n log input timing =>
      exact ⟨valid,n,log,input,timing,of_decide_eq_true checked⟩
    next => cases checked
  · rintro ⟨valid,n,events,input,timing,equal⟩
    refine ⟨valid,?_⟩
    rw [input,timing]
    exact decide_eq_true equal

theorem Waits.pending (ok : Waits env q) : respond env 0 q = none := by
  obtain ⟨n,events,input,timing,equal⟩ := ok.branch
  have noneLeft : AtomicImmediate.choose (compared env.layout n)
      (inspected env.layout 0).reply.result .infinity = none :=
    AtomicImmediate.outside_iff.mpr ⟨equal,by intro impossible; cases impossible⟩
  rw [respond,ok.valid,input,timing]
  change (AtomicImmediate.choose _ _ .infinity >>= _) = none
  rw [noneLeft]
  rfl

theorem notify_gate (ok : admitted l = true) :
    AtomicAccess.access .notify l.target firstIndex () = (.ok ⟨l.fixed.record,0,0⟩,()) := by
  cases l with
  | mk big shared n =>
    obtain ⟨shared',n'⟩ := (Bool.and_eq_true _ _).mp ok
    change shared = true at shared'
    change decide (n = 4 ∨ n = 8) = true at n'
    subst shared
    rcases of_decide_eq_true n' with rfl|rfl <;> cases big <;> rfl

theorem Waits.validated (ok : Waits env q) :
    let l := env.layout
    AtomicAccess.access .waitAsync l.target firstIndex () = (.ok ⟨l.fixed.record,0,0⟩,()) ∧
    AtomicAccess.access .notify l.target firstIndex () = (.ok ⟨l.fixed.record,0,0⟩,()) :=
  ⟨(gate ok.valid).1,notify_gate ok.valid⟩

def observations (env : Environment) (qs : List Query) : List Record :=
  qs.map fun _ => inspected env.layout 0

theorem observed (ok : ∀ q ∈ qs, Waits env q) (little : Bool) :
    Serial (fmt env.layout) (area env.layout little) (observations env qs) zeros zeros ∧
    ∀ r ∈ observations env qs, r.event (fmt env.layout) (area env.layout little) =
      ⟨.seqCst,true,area env.layout little,some 0,none⟩ := by
  induction qs with
  | nil => exact ⟨.nil,fun _ h => by cases h⟩
  | cons q qs ih =>
    obtain ⟨memory,events⟩ := ih (fun x mem => ok x (.tail _ mem))
    have read : (area env.layout little).read zeros = 0 :=
      Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
    refine ⟨.cons read ⟨.read,rfl⟩ memory,?_⟩
    intro r mem
    cases mem with
    | head => rfl
    | tail _ rest => exact events r rest

end JsProof.Test262.AsyncAtomicNotify
