import Test262AtomicWatchTrace

/-!
A count failure and a final message failure are distinct. Counterexamples isolate the registration race and the read/store race. Even an expired wait can produce the expected message after a delayed load.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWatch
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros Span)
open AtomicAgent (View)
open AtomicNotify (Effect Waiter Count State)
open AtomicSuspend (resume2023 notified timed)
open AtomicBatch (held called)
open AtomicRetry (Ready Weave Joint Clear fresh)
open AtomicCell (Record Serial)
open AtomicImmediate (inspected)
open AtomicBatch (Observation)

def run (_strict : Bool) (f : Program) : Option Nat := do
  guard (decide (f.expected = reports 3 true))
  pure 6

structure Runs (_strict : Bool) (f : Program) (n : Nat) : Prop where
  expected : f.expected = reports 3 true
  checks : n = 6
  capability : AtomicRetry.Capability f.big
  reaches : ∀ p, Valid p → Complete f.big p
  observations : ∀ p mail, Valid p → Published p mail → ∀ obs,
    Readback f p mail obs ↔ obs = result p mail

theorem run_iff : run strict f = some n ↔ Runs strict f n := by
  constructor
  · intro ok
    obtain ⟨_,check,ok⟩ := unpack ok
    cases ok
    have matchesText := of_decide_eq_true (GeneratorMeta.guarded check)
    exact ⟨matchesText,rfl,AtomicAgent.capability _,fun _ valid => complete _ valid,
      fun _ _ valid posted _ => classify matchesText valid posted⟩
  · intro ok
    rw [run,ok.expected,ok.checks]
    rfl

structure Witness (f : Program) (p : Plan) (mail : List Text) (out : Observation) : Prop where
  complete : Complete f.big p
  publishes : Published p mail
  stopped : Readback f p mail out
  count : mail.length + p.late.length = 5

theorem Runs.witness (ok : Runs strict f n) (plan : Valid p) (posted : Published p mail) :
    Witness f p mail (result p mail) :=
  ⟨ok.reaches _ plan,posted,(ok.observations _ _ plan posted _).mpr rfl,partial_count plan posted⟩

theorem Runs.passes (ok : Runs strict f n) (plan : Valid p) (posted : Published p mail) :
    (∃ out, Witness f p mail out ∧ out.verdict = .returned) ↔
    p.late = [] ∧ p.position = .seen := by
  constructor
  · rintro ⟨out,w,passed⟩
    rw [(ok.observations p mail plan posted _).mp w.stopped,result] at passed
    split at passed
    · rename_i stored
      dsimp only at passed
      split at passed
      · rename_i seen
        exact ⟨plan.count.mp ((store_iff plan).mp stored),of_decide_eq_true seen⟩
      · cases passed
    · cases passed
  · rintro ⟨empty,seen⟩
    refine ⟨_,ok.witness plan posted,?_⟩
    rw [result,Plan.stores,Plan.observes,empty,seen]
    rfl

def allWait (d : During) (whenRead : Position) : Plan := ⟨[0,1,2],[],d,whenRead⟩
def absent : Plan := ⟨[],[0,1,2],.delayed,.gap⟩
def inbox (p : Plan) := other :: label p.observes :: group p.early

theorem allValid (compatible : pos = .prior → d = .expired) :
    Valid (allWait d pos) :=
  ⟨.refl _,compatible,fun _ => rfl⟩

theorem absentValid : Valid absent :=
  ⟨.refl _,(by intro h; cases h),(by intro h; cases h)⟩

theorem Runs.yes (ok : Runs strict f n) (d : During) :
    Witness f (allWait d .seen) (inbox (allWait d .seen))
      ⟨.returned,n,inbox (allWait d .seen),[]⟩ := by
  rw [ok.checks]
  exact ok.witness (allValid (by intro h; cases h)) (canonical _)

theorem Runs.markerRace (ok : Runs strict f n) (d : During) :
    Witness f (allWait d .gap) (inbox (allWait d .gap))
      ⟨.wrongText,n,inbox (allWait d .gap),[]⟩ := by
  rw [ok.checks]
  exact ok.witness (allValid (by intro h; cases h)) (canonical _)

theorem Runs.alreadyRead (ok : Runs strict f n) :
    Witness f (allWait .expired .prior) (inbox (allWait .expired .prior))
      ⟨.wrongText,n,inbox (allWait .expired .prior),[]⟩ := by
  rw [ok.checks]
  exact ok.witness (allValid (fun _ => rfl)) (canonical _)

theorem Runs.missed (ok : Runs strict f n) :
    Witness f absent (inbox absent) ⟨.wrongCount 0 3,1,[],inbox absent⟩ :=
  ok.witness absentValid (canonical _)

end JsProof.Test262.AtomicWatch
