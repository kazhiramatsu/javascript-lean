import Test262TemporalBagEventsConvert

/-!
Accumulate events and results in lockstep. This holds for any existing
log, including the prefix from a previous argument. Operational replay
uses Proxy [[Get]] and ToPrimitive, while the certificate only reduces
the smaller labels and value computations.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBagEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii)
open TemporalLex (Reader take word string endTest)

abbrev Step := Text × Hint
abbrev Steps := List Step

def run (b : Bag) : Steps → Events → Option (List V × Events)
  | [],log => some ([],log)
  | (k,h)::tail,log => do
    let (x,t) ← observe b log k h
    let (xs,u) ← run b tail t
    return (x::xs,u)

def verify (b : Bag) : Steps → Bool
  | [] => true
  | (k,h)::tail => compatible (b.skip k) h (b.fetch k) && verify b tail

def events (b : Bag) : Steps → Events
  | [] => []
  | (k,h)::tail => labels (b.path k) (b.skip k) h (b.fetch k) ++ events b tail

def results (b : Bag) (xs : Steps) :=
  xs.map fun ⟨k,_⟩ => b.fetch k

structure Reads (b : Bag) (xs : Steps) (values : List Literal) (out : Events) : Prop where
  valid : verify b xs = true
  literals : values = results b xs
  actual : ∀ log, run b xs log = some (values.map Literal.value,log ++ out)

variable {b : Bag} {xs : Steps}

theorem replay (ok : verify b xs = true) (log : Events) :
    run b xs log = some ((results b xs).map Literal.value,log ++ events b xs) := by
  induction xs generalizing log with
  | nil => simp [results,events,run]
  | cons x tail ih =>
    obtain ⟨k,h⟩ := x
    rw [verify,Bool.and_eq_true] at ok
    rw [run,observed _ _ _ ok.1]
    dsimp only [Bind.bind,Option.bind]
    rw [ih ok.2]
    simp only [results,events,List.map_cons,List.append_assoc]
    rfl

theorem verifiedReads (ok : verify b xs = true) :
    Reads b xs (results b xs) (events b xs) := ⟨ok,rfl,replay ok⟩

theorem unique {log out vs}
    (ok : verify b xs = true) (h : run b xs log = some (vs,out)) :
    vs = (results b xs).map Literal.value ∧ out = log ++ events b xs := by
  rw [replay ok] at h
  cases h
  exact ⟨rfl,rfl⟩

def checkLog (actual expected : Events) := TemporalObserved.agrees actual expected

theorem log_eq {actual expected} (h : checkLog actual expected = true) : actual = expected :=
  TemporalObserved.agrees_iff.mp h

end JsProof.Test262.TemporalBagEvents
