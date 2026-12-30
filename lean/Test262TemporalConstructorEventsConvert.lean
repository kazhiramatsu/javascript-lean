import Test262TemporalConstructorEventsRead

/-!
A wrapper created by the map callback contains an exact numeric
value and its decimal index label. The constructor converts each object
with the number hint. The private wrapper projection of the observer
always uses slot 4 for the current receiver, regardless of its index.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open TemporalBagEvents.Read (binding empty array compare)
open TemporalTypes (Available Walk)
open TemporalBagEvents (State getLabel callLabel)
open TemporalDifferenceEvents (dummy)

def label (i : Nat) := ascii "(argument " ++ Render.decimal i ++ ascii ")"
def literal (n : Nat) := Literal.integer n
def numbers (xs : List Nat) := xs.map (fun n => (literal n).value)

def state (i n : Nat) (log : Events) : State := ⟨log,label i,(literal n).value⟩

def pair (i : Nat) : Events :=
  let k := label i ++ ascii ".valueOf"
  [getLabel k,callLabel k]

def Fetch (i n : Nat) :=
  ∀ log, TemporalBagEvents.convert (TemporalBagEvents.realm dummy (state i n log))
    (.object 4) .number =
    some (.normal (literal n).value,TemporalBagEvents.realm dummy (state i n (log ++ pair i)))

theorem fetch (i n) : Fetch i n := by
  intro log
  let k := label i ++ ascii ".valueOf"
  change some (Completion.normal (literal n).value,TemporalBagEvents.realm dummy
    (state i n ((log ++ [getLabel k]) ++ [callLabel k]))) = _
  rw [List.append_assoc]
  rfl

def eventsFor : Nat → List Nat → Events
  | _,[] => []
  | i,_::xs => pair i ++ eventsFor (i+1) xs

inductive Converts : Nat → List Nat → Events → Events → Prop where
  | nil {i log} : Converts i [] log log
  | step {i n xs log out} : Fetch i n → (literal n).Exact →
      Converts (i+1) xs (log ++ pair i) out →
      Converts i (n::xs) log out

theorem converts (i : Nat) (xs : List Nat) (log : Events)
    (safe : ∀ n, n ∈ xs → (literal n).Exact) :
    Converts i xs log (log ++ eventsFor i xs) := by
  induction xs generalizing i log with
  | nil => rw [eventsFor,List.append_nil]; exact .nil
  | cons n xs ih =>
    rw [eventsFor,← List.append_assoc]
    exact .step (fetch _ _) (safe n (.head _))
      (ih _ _ (fun k h => safe k (.tail _ h)))

end JsProof.Test262.TemporalConstructorEvents
