import Test262AsyncAtomicRaceTrace

/-!
The counter and the data slot are disjoint. The two successful counter loads read one even if registration is delayed beyond notify. Both linearizations use the same byte semantics and the exact same reported startup value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicRace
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
open AsyncAtomicAgent (Ledger message unit Reading Started)
open Async (Outcome)

open AtomicAgent (Merge Ordered Together)

def counters (v : View) : Nat → List Record
  | 0 => [AtomicAgent.mark v,inspected v.layout 1,inspected v.layout 1]
  | n+1 => inspected v.layout 0 :: counters v n

theorem merged (v : View) (polls : Nat) (place : Place) :
    Merge [inspected v.layout 0] (counters v polls) (project v (schedule polls place)) := by
  induction polls with
  | succ _ ih => exact .counter ih
  | zero =>
    cases place with
    | beforeFirst => exact .counter (.data (.counter (.counter .nil)))
    | beforeSecond => exact .counter (.counter (.data (.counter .nil)))
    | beforeNotify | missed => exact .counter (.counter (.counter (.data .nil)))

theorem sequential (v : View) (n : Nat) : Ordered (counters v n) := by
  induction n with
  | zero =>
    intro r mem
    cases mem with
    | head => rfl
    | tail _ mem =>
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
      (.cons one ⟨.read,rfl⟩ (.cons one ⟨.read,rfl⟩ .nil)),one⟩
  | succ _ ih =>
    obtain ⟨t,tail,one⟩ := ih
    exact ⟨t,.cons zero ⟨.read,rfl⟩ tail,one⟩

theorem access (v : View) :
    let l := v.layout
    let second := AtomicAccess.Location.mk l.fixed.record 1 l.fixed.record.view.element.bytes
    let first := AtomicAccess.Location.mk l.fixed.record 0 0
    AtomicAccess.access .add l.target AtomicAgent.indexOne () = (.ok second,()) ∧
    AtomicAccess.access .load l.target AtomicAgent.indexOne () = (.ok second,()) ∧
    AtomicAccess.access .waitAsync l.target AtomicCell.firstIndex () = (.ok first,()) ∧
    AtomicAccess.access .notify l.target AtomicCell.firstIndex () = (.ok first,()) :=
  ⟨(AtomicAgent.access v).1,(AtomicAgent.access v).2.1,
    by cases v <;> rfl,(AtomicAgent.access v).2.2.2.2⟩

theorem infinite (v : View) :
    AtomicCell.integer v.format (v.word 0) = some 0 ∧
    AtomicImmediate.clamp .nan = .infinity ∧
    AtomicImmediate.choose (AtomicImmediate.compared v.layout 0)
      (inspected v.layout 0).reply.result .infinity = none := by
  cases v <;> exact ⟨rfl,rfl,rfl⟩

theorem physical (v : View) (little : Bool) (n : Nat) (place : Place) :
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

end JsProof.Test262.AsyncAtomicRace
