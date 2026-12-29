import Test262AtomicRetryResponses

/-!
The parser retains the expected count and report at every source assertion. The executable parent guard consumes all calls and reports. Its proof treats assignment and strict equality as separate steps.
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

inductive Client where
  | idle
  | pair (m : Mode)
  deriving Lean.ToExpr, Repr, DecidableEq

inductive Claim where
  | gap (args : Notice) (n : Nat)
  | loop (args : Notice) (n : Nat) (report : Text)
  deriving Lean.ToExpr, Repr, DecidableEq

structure Program where
  client : Client
  checks : List Claim
  deriving Lean.ToExpr, Repr, DecidableEq

def loops (m : Mode) : List Claim :=
  [.loop (m.args 0) 1 (ascii "ok"),.loop (m.args 1) 1 (ascii "ok")]

def prescribed : Client → List Claim
  | .idle => [.gap ⟨.nat 1,.nat 1⟩ 0]
  | .pair .shared => loops .shared
  | .pair (.split v) => [.gap ⟨.nat 1,.omitted⟩ 0,.gap ⟨.nat 3,.omitted⟩ 0] ++ loops (.split v)

/-- Each evaluation assigns the call's result into woken. The strict
comparison consumes exactly the zero prefix and one terminal value. -/
def poll : List Nat → Option (Nat × List Nat)
  | [] => none
  | 0::xs => poll xs
  | (n+1)::xs => some (n+1,xs)

inductive Assigned : List Nat → Nat → List Nat → Prop where
  | updated : Assigned ((n+1)::xs) (n+1) xs
  | again : Assigned xs n rest → Assigned (0::xs) n rest

theorem assigned_iff : poll xs = some (n,tail) ↔ Assigned xs n tail := by
  constructor
  · intro ok
    induction xs with
    | nil => cases ok
    | cons value xs ih =>
      cases value with
      | zero => exact .again (ih ok)
      | succ => cases ok; exact .updated
  · intro ok
    induction ok with
    | updated => rfl
    | again _ ih => exact ih

theorem Feed.polled (ok : Feed ns agents) (cons : agents = x::xs) :
    ∃ tail, poll ns = some (1,tail) ∧ Feed tail xs := by
  induction ok with
  | nil => cases cons
  | zero _ ih =>
    obtain ⟨tail,hit,feed⟩ := ih cons
    exact ⟨tail,hit,feed⟩
  | one prior => cases cons; exact ⟨_,rfl,prior⟩

/-- Evaluate all the count and string assertions. A truncated poll, extra
item or missing report rejects the observation. -/
def evaluate : List Claim → List Nat → List Text → Bool
  | [],[],[] => true
  | .gap _ expected :: cs, n::ns, replies =>
      decide (n = expected) && evaluate cs ns replies
  | .loop _ expected text :: cs, ns, got::rest =>
      match poll ns with
      | none => false
      | some (n,tail) => decide (n = expected) && decide (got = text) && evaluate cs tail rest
  | _,_,_ => false

theorem success (feed : Feed ns [x,x.other]) (m : Mode) :
    evaluate (loops m) ns [ascii "ok",ascii "ok"] = true := by
  obtain ⟨left,hit,right⟩ := feed.polled rfl
  obtain ⟨last,hit',rest⟩ := right.polled rfl
  cases rest
  rw [loops,evaluate,hit]
  simp only [evaluate,hit',decide_true, Bool.true_and]

def observed : Mode → List Nat → List Nat
  | .shared, ns => ns
  | .split _, ns => 0::0::ns

theorem verify (ok : Steps m .empty cs (.done first))
    (a : Receive first r) (b : Receive first.other s) :
    evaluate (prescribed (.pair m)) (observed m (counts cs))
      ((report r ++ report s).map Prod.snd) = true := by
  have eqn := success (delivered ok).2.1 m
  rw [a.once,b.once]
  cases m <;> exact eqn

end JsProof.Test262.AtomicRetry
