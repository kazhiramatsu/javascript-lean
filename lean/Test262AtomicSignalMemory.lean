import Test262AsyncAtomicRaceMemory
import Test262Reflexivity

/-!
The synchronous waitUntil helper loads the ready word once more after any finite string of failed polls. There is no async post-yield load. The projection ignores notifications, preserving the blocking agent's data read in all three linearizations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSignal
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicAgent (Merge Ordered Together Limit Notice)

open AsyncAtomicRace (Event project spins)

inductive Position where
  | beforeLoad | beforeNotify | afterNotify
  deriving Repr, Lean.ToExpr, DecidableEq

def order : Position → List Event
  | .beforeLoad => [.register,.load true,.notify]
  | .beforeNotify => [.load true,.register,.notify]
  | .afterNotify => [.load true,.notify,.register]

def schedule (n : Nat) (p : Position) := spins n ++ (.announce :: order p)

def counters (v : View) : Nat → List Record
  | 0 => [AtomicAgent.mark v,inspected v.layout 1]
  | n+1 => inspected v.layout 0 :: counters v n

theorem merged (v : View) (polls : Nat) (place : Position) :
    Merge [inspected v.layout 0] (counters v polls) (project v (schedule polls place)) := by
  induction polls with
  | succ _ ih => exact .counter ih
  | zero =>
    cases place with
    | beforeLoad => exact .counter (.data (.counter .nil))
    | beforeNotify | afterNotify => exact .counter (.counter (.data .nil))

theorem sequential (v : View) (n : Nat) : Ordered (counters v n) := by
  induction n with
  | zero =>
    intro r mem
    cases mem with
    | head => rfl
    | tail _ mem =>
      cases mem with
      | head => rfl
      | tail _ mem => cases mem
  | succ n ih =>
    intro r mem
    cases mem with
    | head => rfl
    | tail _ mem => exact ih r mem

theorem counter (v : View) (little : Bool) (n : Nat) :
    ∃ t, Serial v.format (v.counter little) (counters v n) zeros t ∧
      (v.counter little).read t = 1 := by
  have zero : (v.counter little).read zeros = 0 :=
    Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  induction n with
  | zero =>
    let t := (AtomicAgent.mark v).commit (v.counter little) zeros
    have width : (v.counter little).width = v.format.width := by cases v <;> rfl
    have one : (v.counter little).read t = 1 :=
      Record.observes (AtomicAgent.marked v) width zero
    exact ⟨t,.cons zero (AtomicAgent.marked v)
      (.cons one ⟨.read,rfl⟩ .nil),one⟩
  | succ _ ih =>
    obtain ⟨t,tail,one⟩ := ih
    exact ⟨t,.cons zero ⟨.read,rfl⟩ tail,one⟩

theorem physical (v : View) (little : Bool) (n : Nat) (place : Position) :
    ∃ t, Together v.format (v.data little) (v.counter little)
      (project v (schedule n place)) zeros t ∧
      (v.data little).read t = 0 ∧ (v.counter little).read t = 1 := by
  obtain ⟨k,count,one⟩ := counter v little n
  have zero : (v.data little).read zeros = 0 :=
    Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  have data : Serial v.format (v.data little) [inspected v.layout 0] zeros zeros :=
    .cons zero ⟨.read,rfl⟩ .nil
  have sc : Ordered [inspected v.layout 0] := by
    intro r mem
    cases mem with
    | head => rfl
    | tail _ more => cases more
  obtain ⟨t,log,a,b⟩ := (merged v n place).interleave
    (AtomicAgent.separate v little).1 (AtomicAgent.separate v little).2 data count sc
    (sequential v n) rfl rfl (by cases v <;> rfl) (by cases v <;> rfl)
  exact ⟨t,log,a.trans zero,b.trans one⟩

end JsProof.Test262.AtomicSignal
