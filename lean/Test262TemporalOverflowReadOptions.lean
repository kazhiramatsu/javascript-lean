import Test262TemporalOverflowReadMalformed

/-!
Use the conversion machinery of the propertyBagObserver model and the construction vocabulary of GetTemporalOffsetOption. The display vocabulary for offset would reject ignore. Every Get forwards to the original target with the proxy as receiver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflowRead
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open TemporalInvalid (Realm Site Ready Live)
open TemporalDefault (Expect)
open TemporalLex (take Reader word string family arrow)
open TemporalTypes (TypeErrorInfo Global Fault Caught Clean Stored)
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i d a : ObjectId}
variable {f : Family} {s : Text} {b : Bag} {p : Program} {x : Series} {v : ISO.Reading}
variable {keys : List Field} {events : List Event} {opt : Setup}

def order (f : Family) := Constrain.keys (decide (f = .zonedDateTime))

def value : Field → Text
  | .disambiguation => ascii "compatible"
  | .offset => ascii "ignore"
  | _ => ascii "reject"

def collect (b : Bag) : List Field → Option (List Event)
  | [] => some []
  | k::ks => do
    let .text text ← fetch k b | none
    if text = value k ∧ Options.read false text k = .next ∧ supported k (.text text) = true then
      return observe k (.text text) ++ (← collect b ks)
    else none

inductive Taking (b : Bag) : List Field → List Event → Prop where
  | done : Taking b [] []
  | next {k ks es text} :
      fetch k b = some (.text text) → text = value k → Options.read false text k = .next →
      supported k (.text text) = true → Taking b ks es →
      Taking b (k :: ks) (observe k (.text text) ++ es)

theorem taken (h : collect b keys = some events) : Taking b keys events := by
  induction keys generalizing events with
  | nil => cases h; exact .done
  | cons k ks ih =>
    rw [collect] at h
    obtain ⟨entry,hit,h⟩ := Assign.bind_some_iff.mp h
    cases entry with
    | text text =>
      dsimp only at h
      split at h
      · rename_i ok
        obtain ⟨es,ok',h⟩ := Assign.bind_some_iff.mp h
        cases h
        exact .next hit ok.1 ok.2.1 ok.2.2 (ih ok')
      · cases h
    | _ => cases h

open TemporalObserved (Handles results unfoldReads critical critical_get)

theorem Taking.actual (reads : Taking b keys events) (log : List Event) :
    unfoldReads b keys log = some (results b keys,log ++ events) := by
  induction reads generalizing log with
  | done => simp [unfoldReads,results]
  | next hit _ _ ok _ ih =>
    rw [unfoldReads,critical_get log hit ok]
    dsimp only [Bind.bind,Option.bind]
    rw [ih]
    simp [results,hit]

theorem Taking.atKey (reads : Taking b keys events) {k : Field} (mem : k ∈ keys) :
    fetch k b = some (.text (value k)) ∧ Options.read false (value k) k = .next ∧
    ∀ log, critical b log k =
      some ((Entry.text (value k)).value,log ++ observe k (.text (value k))) := by
  induction reads with
  | done => cases mem
  | next hit eq allowed ok _ ih =>
    cases mem with
    | head =>
      subst_vars
      exact ⟨hit,allowed,fun log => critical_get log hit ok⟩
    | tail _ h => exact ih h

theorem Taking.overflow (reads : Taking b (order f) events) :
    fetch .overflow b = some (.text (ascii "reject")) := by
  apply (reads.atKey (k := .overflow) ?_).1
  unfold order Constrain.keys
  split <;> simp

structure Consumed (b : Bag) (f : Family) (events : List Event)
    (w : World S) (d i : ObjectId) : Prop where
  methods : Taking b (order f) events
  log : ∀ prior, unfoldReads b (order f) prior = some (results b (order f),prior ++ events)
  reflect : ∀ k, k ∈ order f → ∀ call, Objects.get call w.heap d
    (TemporalOptions.fieldKey k) (.object i) 1 = some (.normal (Entry.text (value k)).value,w.heap)
  rejects : fetch .overflow b = some (.text (ascii "reject"))

theorem consumed {labels} (reads : Taking b (order f) events) (live : Handles b labels w a d i) :
    Consumed b f events w d i :=
  ⟨reads,reads.actual,fun _ mem call => live.reflect (reads.atKey mem).1 call,reads.overflow⟩

end JsProof.Test262.TemporalOverflowRead
