import Test262AtomicRetryQueue

/-!
Concrete notification results are observed on the original AtomicNotify state. Replaying any admissible action prefix produces exactly one concrete state.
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

open AtomicNotify (State notify)
variable {S : Type}

/-- The request is selected by the program counter before the count is known.
The second call in shared mode supplies neither an index nor a count. -/
def Mode.call : Mode → Nat → Nat × Count
  | .shared,0 => (0,.finite 1)
  | .shared,_+1 => (0,.unlimited)
  | .split v,0 => (AsyncAtomicLocation.point v .b,.unlimited)
  | .split v,_+1 => (AsyncAtomicLocation.point v .a,.unlimited)

def fire (m : Mode) (i : Nat) (s : State S) :=
  notify 0 (m.call i).1 (m.call i).2 s

theorem call_live (m : Mode) (ok : p.live = true) :
    m.call p.sentList.length = m.request p := by
  cases p <;> cases m <;> first | rfl | cases ok

/-- A miss is a call that stores zero into woken, re-testing the same
comparison. A nonzero return is checked, then its own report is consumed
before a later successful call. This projects away host mailbox polling. -/
inductive Actual (m : Mode) : Nat → State S → List Command → State S → Prop where
  | stop : Actual m i s [] s
  | park : Actual m i (register m x s) cs t → Actual m i s (.park x::cs) t
  | miss : fire m i s = (0,u) → Actual m i u cs t → Actual m i s (.miss::cs) t
  | wake : fire m i s = (1,u) → u.events = s.events ++ [.wake x.id] →
      Actual m (i+1) u cs t → Actual m i s (.wake x::cs) t

variable {base s : State S} {p q : Pool}

theorem Actual.unique (one : Actual m i s cs t) (two : Actual m i s cs u) : t = u := by
  induction one generalizing u with
  | stop => cases two; rfl
  | park _ ih => cases two; exact ih (by assumption)
  | miss call _ ih =>
    cases two with
    | miss alt tail => cases call.symm.trans alt; exact ih tail
  | wake call _ _ ih =>
    cases two with
    | wake alt _ tail => cases call.symm.trans alt; exact ih tail

theorem grant_live (ok : p.grant m = some (x,q)) :
    p.live = true ∧ q.sentList = p.sentList ++ [x] := by
  cases p with
  | empty | done => cases ok
  | single y | pair y => cases y <;> cases m <;> cases ok <;> exact ⟨rfl,rfl⟩
  | sent y b => cases b <;> cases y <;> cases m <;> cases ok <;> exact ⟨rfl,rfl⟩

theorem park_keeps (ok : p.insert x = some q) :
    q.sentList = p.sentList := by
  cases p with
  | empty => cases ok; rfl
  | single y => cases y <;> cases x <;> cases ok <;> rfl
  | pair | done => cases ok
  | sent y b => cases b <;> cases y <;> cases x <;> cases ok <;> rfl

theorem Steps.actual (ok : Steps m p cs q) (h : Frame base m p s) :
    ∃ t, Actual m p.sentList.length s cs t ∧ Frame base m q t := by
  induction ok generalizing s with
  | nil => exact ⟨s,.stop,h⟩
  | @cons p c q rest r one _ ih =>
    cases one with
    | park ins =>
      obtain ⟨t,actual,post⟩ := ih (h.placed ins)
      rw [park_keeps ins] at actual
      exact ⟨t,.park actual,post⟩
    | miss live ok =>
      obtain ⟨zero,middle⟩ := h.miss ok
      obtain ⟨t,actual,post⟩ := ih middle
      have call : fire m p.sentList.length s = (0,(ring m p s).2) := by
        rw [fire,call_live m live]
        exact Prod.ext zero rfl
      exact ⟨t,.miss call actual,post⟩
    | @wake _ _ x ok =>
      obtain ⟨live,order⟩ := grant_live ok
      obtain ⟨one,middle⟩ := h.wake ok
      obtain ⟨t,actual,post⟩ := ih middle
      rw [order,List.length_append] at actual
      have call : fire m p.sentList.length s = (1,(ring m p s).2) := by
        rw [fire,call_live m live]
        exact Prod.ext one rfl
      have events := middle.emitted
      rw [← (granted ok).2.1,← List.append_assoc,← h.emitted] at events
      exact ⟨t,.wake call events actual,post⟩

end JsProof.Test262.AtomicRetry
