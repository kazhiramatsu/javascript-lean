import Test262AtomicRetryCalls

/-!
Project the serial calls to the parent and the signalled worker identities. Registrations do not consume comparisons. Arbitrary misses precede the first and second positive replies.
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

def counts : List Command → List Nat
  | [] => []
  | .park _::cs => counts cs
  | .miss::cs => 0::counts cs
  | .wake _::cs => 1::counts cs

def order : List Command → List Agent
  | [] => []
  | .wake x::cs => x::order cs
  | _::cs => order cs

def arrivals : List Command → List Agent
  | [] => []
  | .park x::cs => x::arrivals cs
  | _::cs => arrivals cs

theorem Steps.forwarded (ok : Steps m p cs q) :
    p.sentList ++ order cs = q.sentList := by
  induction ok with
  | nil => exact List.append_nil _
  | cons one _ ih =>
    cases one with
    | park ok => rw [park_keeps ok] at ih; exact ih
    | miss => exact ih
    | wake ok =>
      rw [(grant_live ok).2,List.append_assoc] at ih
      exact ih

/-- A finite response log represented by the parent while tests. Each
positive call owns exactly one subsequent successful read. -/
inductive Feed : List Nat → List Agent → Prop where
  | nil : Feed [] []
  | zero : Feed ns (x::xs) → Feed (0::ns) (x::xs)
  | one : Feed ns xs → Feed (1::ns) (x::xs)

theorem Steps.nonempty (ok : Steps m p cs (.done first)) (live : p.live = true) :
    order cs ≠ [] := by
  intro empty
  have same := ok.forwarded
  rw [empty,List.append_nil] at same
  cases p with
  | done => cases live
  | _ => cases same

theorem Steps.feed (ok : Steps m p cs q) (closed : q = .done first) :
    Feed (counts cs) (order cs) := by
  induction ok with
  | nil => exact .nil
  | @cons p _ _ commands r one rest ih =>
    cases one with
    | park => exact ih closed
    | wake => exact .one (ih closed)
    | miss live =>
      subst r
      have next := rest.nonempty live
      have tail := ih rfl
      change Feed (0::counts commands) (order commands)
      cases h : order commands with
      | nil => exact (next h).elim
      | cons x xs => rw [h] at tail; exact .zero tail

theorem delivered (ok : Steps m .empty cs (.done first)) :
    order cs = [first,first.other] ∧ Feed (counts cs) [first,first.other] ∧
    (m = .shared ∨ first = .b) := by
  have result : order cs = [first,first.other] := ok.forwarded
  have feed := ok.feed rfl
  rw [result] at feed
  exact ⟨result,feed,ok.valid trivial⟩

/-- Unbounded null results of the host getReport API are represented by
their exact finite prefix before each successful read. No clock is used. -/
inductive Receive (x : Agent) : List (Option (Agent × Text)) → Prop where
  | read : Receive x [some (x,ascii "ok")]
  | wait : Receive x rest → Receive x (none::rest)

def replies (x : Agent) : Nat → List (Option (Agent × Text))
  | 0 => [some (x,ascii "ok")]
  | n+1 => none::replies x n

theorem receive_iff :
    Receive x rs ↔ ∃ n, rs = replies x n := by
  constructor
  · intro ok
    induction ok with
    | read => exact ⟨0,rfl⟩
    | wait _ ih =>
      obtain ⟨n,rfl⟩ := ih
      exact ⟨n+1,rfl⟩
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact .read
    | succ _ ih => exact .wait ih

def report (rs : List (Option (Agent × Text))) := rs.filterMap id

theorem Receive.once (ok : Receive x rs) : report rs = [(x,ascii "ok")] := by
  induction ok with
  | read => rfl
  | wait _ ih => exact ih

end JsProof.Test262.AtomicRetry
