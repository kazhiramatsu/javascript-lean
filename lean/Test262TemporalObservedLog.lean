import Test262TemporalObservedConversions

/-!
Compose complete accesses through the log. The theorem is valid
for every previously recorded prefix. The only observable output
of each conversion is its value and the resulting sequence of events.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalObserved
open Objects Objects.Temporal
open Objects.Temporal.Observed
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

def unfoldReads (b : Bag) : List Field → List Event → Option (List (Field × Objects.Value) × List Event)
  | [],log => some ([],log)
  | k::ks,log => do
    let (x,t) ← critical b log k
    let (xs,u) ← unfoldReads b ks t
    return ((k,x)::xs,u)

def results (b : Bag) (ks : List Field) :=
  ks.map fun k => (k,((fetch k b).getD .absent).value)

variable {b : Bag} {keys : List Field} {events : List Event} {q : Plan}
  {k : Options.Kind} {f : Family} {err : Reason}

theorem projected (proof : Reads b keys events) (log : List Event) :
    unfoldReads b keys log = some (results b keys,log ++ events) := by
  induction proof generalizing log with
  | done => simp [results,unfoldReads]
  | @next key v ks rest found ok _ ih =>
    rw [unfoldReads,critical_get log found (supported_good ok)]
    dsimp only [Bind.bind,Option.bind]
    rw [ih]
    simp [results,found]

private theorem appended (key : Field) (v : Entry) (rest : List Event) :
    (observe key v ++ rest).filterMap access = key :: rest.filterMap access := by
  cases v <;> rfl

theorem early_projection {key : Field} (proof : Early b keys events key) (log : List Event) :
    unfoldReads b (events.filterMap access) log =
      some (results b (events.filterMap access),log ++ events) := by
  induction proof generalizing log with
  | @stop k v tail found bad =>
    have order : (observe k v).filterMap access = [k] := by cases v <;> rfl
    rw [order,unfoldReads,critical_get log found (supported_bad bad)]
    simp [unfoldReads,results,found]
  | next found good _ ih =>
    rw [appended,unfoldReads,critical_get log found (supported_good good)]
    dsimp only [Bind.bind,Option.bind]
    rw [ih]
    simp [results,found]

theorem projection {reason : Cause} (proof : Rejection k f b q events reason) (log : List Event) :
    unfoldReads b (events.filterMap access) log =
      some (results b (events.filterMap access),log ++ events) := by
  cases proof with
  | option _ bad => exact early_projection bad log
  | combination late =>
    rw [late.gets.order]
    exact projected late.gets log

theorem actual_before (late : Late k f b q events err) {xs t}
    (recorded : unfoldReads b q.reads [] = some (xs,t)) :
    xs = results b q.reads ∧ t = events ∧
      Options.readOrder k f = some ((t.filterMap access).map Step.get ++
        q.checks.map fun ⟨key,g⟩ => Step.validate key g) := by
  rw [projected late.gets] at recorded
  cases recorded
  exact ⟨rfl,rfl,late.before_validation.1⟩

def agrees (actual expected : List Text) : Bool :=
  match actual,expected with
  | [],[] => true
  | a::rest,b::tail => decide (a = b) && agrees rest tail
  | _,_ => false

theorem agrees_iff {a b} : agrees a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [agrees]
  | cons v rest ih => cases b <;> simp [agrees,ih]

end JsProof.Test262.TemporalObserved
