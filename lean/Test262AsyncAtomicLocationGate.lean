import Test262AsyncAtomicLocationQueue

/-!
A partial call trace runs the gap probes and the wake at two. The fourth notification is a suspended continuation requiring the awaited report from two. A may still register during that await.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicLocation
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AsyncAtomicRace (Clock Serviced Polling Repeated First clear pending sent failed Caught)
open AsyncAtomicPair (Agent expected second counters)
open AtomicWaitGate (Layout)

/-- A's enrollment relative to B's successful notification and its
own notification. Registrations and notices on 1 or 3 commute by frame. -/
inductive Time where
  | beforeB | between | late
  deriving DecidableEq, Repr

structure Plan where
  order : Agent
  right : Bool
  left : Time
  deriving Repr

def Time.early : Time → Bool
  | .beforeB => true
  | _ => false

def Time.timely : Time → Bool
  | .late => false
  | _ => true

def initial (v : View) (order : Agent) : Bool → Bool → Queue
  | false,false => clear
  | true,false => enroll v .a clear
  | false,true => enroll v .b clear
  | true,true => enroll v order.other (enroll v order clear)

theorem initialized (v : View) (order : Agent) (left right : Bool) :
    Frame v (initial v order left right) left right [] := by
  cases left <;> cases right
  · exact start v
  · exact (start v).enterB
  · exact (start v).enterA
  · cases order
    · exact (start v).enterA.enterB
    · exact (start v).enterB.enterA

structure Prefix where
  first : Nat
  second : Nat
  third : Nat
  state : Queue

def before (v : View) (p : Plan) : Prefix :=
  let s := initial v p.order p.left.early p.right
  let (one,t) := ring v 1 s
  let (three,u) := ring v 3 t
  let (two,w) := ring v 2 u
  ⟨one,three,two,w⟩

theorem first_checks (v : View) (p : Plan) :
    (before v p).first = 0 ∧ (before v p).second = 0 ∧
    (before v p).third = flag p.right ∧
    Frame v (before v p).state p.left.early false (signal .b p.right) := by
  obtain ⟨one,next⟩ := (initialized v p.order p.left.early p.right).gap1
  obtain ⟨three,third⟩ := next.gap3
  obtain ⟨two,done⟩ := third.noticeB
  exact ⟨one,three,two,done⟩

def later (v : View) (s : Queue) : Time → Queue
  | .between => enroll v .a s
  | _ => s

theorem Frame.later (h : Frame v s t.early false es) :
    Frame v (AsyncAtomicLocation.later v s t) t.timely false es := by
  cases t with
  | between => exact h.enterA
  | beforeB | late => exact h

/-- Only a successful read of B's report enters this continuation. -/
def resume (v : View) (p : Plan) (s : Queue) (message : Text) : Option (Nat × Queue) :=
  if message = notifiedText then some (ring v 0 (later v s p.left)) else none

theorem after_report (v : View) (p : Plan) (ok : p.right = true) :
    ∃ t, resume v p (before v p).state notifiedText = some (flag p.left.timely,t) ∧
      Frame v t false false ([sent 2] ++ signal .a p.left.timely) := by
  obtain ⟨_,_,_,h⟩ := first_checks v p
  rw [ok] at h
  obtain ⟨count,final⟩ := (Frame.later (t := p.left) h).noticeA
  refine ⟨_,?_,final⟩
  rw [resume,ite_eq_left rfl,← count]

theorem wrong_report (v : View) (p : Plan) (s : Queue) (bad : actual ≠ notifiedText) :
    resume v p s actual = none := ite_eq_right bad

inductive Branch where
  | missB | missA | passed
  deriving Lean.ToExpr, Repr, DecidableEq

def Plan.branch (p : Plan) :=
  if p.right then (if p.left.timely then Branch.passed else .missA) else .missB

theorem timely_iff (p : Plan) : p.branch = .passed ↔
    p.right = true ∧ p.left.timely = true := by
  cases p with
  | mk order right left => cases order <;> cases right <;> cases left <;> decide

theorem middle (order : Agent) : (Plan.mk order true .between).branch = .passed := by
  rfl

end JsProof.Test262.AsyncAtomicLocation
