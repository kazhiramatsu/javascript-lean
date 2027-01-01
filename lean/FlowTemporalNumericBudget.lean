import FlowTemporalNumericBody
import FlowTemporalFutureCells

/-!
An inline operand is constructed even if conversion fails. The valid
comparison operand is converted to another instance only when it comes
first. Account separately for the plain-time bag and for the caught
error on every invocation. The same cost rules apply to heterogeneous
failure loops.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNumericComposition
open Objects Objects.Temporal TemporalNumeric
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j : ObjectId} {a : Attempt} {b : Option Fixture}
  {strict : Bool} {p : TemporalNumeric.Program} {xs ys : List Attempt} {k : Like.Route}


open TemporalFutureComposition (Growth unchanged add push constructed creation exception)

def prepareCost : Option Fixture → Nat
  | none => 0
  | some _ => 1

theorem setup_growth (made : TemporalInvalid.Setup r w b i t) :
    Growth w t (prepareCost b) 0 := by
  cases made with
  | empty => exact unchanged _
  | bind init => exact constructed init

def operandCost : TemporalInvalid.Operand → Nat
  | .bound => 0
  | .fresh _ => 1

theorem operand_growth {other : TemporalInvalid.Operand}
    (made : TemporalInvalid.Evaluate r w i other j t) :
    Growth w t (operandCost other) 0 := by
  cases made with
  | ref => exact unchanged _
  | fresh init => exact constructed init

theorem prior_growth {first : Bool} (step : TemporalInvalid.BeforeString r w i first t) :
    Growth w t (if first then 0 else 1) 0 := by
  cases step with
  | first => exact unchanged _
  | second _ alloc _ => exact (creation alloc).2

def entryCost : Attempt → Nat
  | .compare badFirst other => operandCost other + (if badFirst then 0 else 1)
  | .plainTimeBag => 1
  | _ => 0

theorem entry_growth (step : Entry r s w i x a t) : Growth w t (entryCost a) 0 := by
  cases step with
  | regular call =>
    cases call with
    | direct | member => exact unchanged _
    | compare _ got _ made => exact add (operand_growth got) (prior_growth made)
  | time _ _ _ eq _ _ => cases eq; exact push _ _ _

def cost (a : Attempt) := entryCost a + 1

def sum : List Attempt → Nat
  | [] => 0
  | a::xs => cost a + sum xs

theorem series_growth {pos : Nat} {act : TemporalInfinity.Step S Attempt}
    (each : ∀ {a w t}, act a w t → Growth w t (cost a) 0)
    (run : TemporalInfinity.Series act (fun _ _ _ => True) w pos xs t) : Growth w t (sum xs) 0 := by
  induction run with
  | done => exact unchanged _
  | next _ step _ ih => exact add (each step) ih

theorem body_growth (run : Body strict r e p i x w t) :
    Growth w t (sum p.attempts) 0 := by
  refine series_growth (pos:=0) ?_ run.2.2.1
  intro a w u call
  obtain ⟨_,_,_,_,entered,_,_,caught⟩ := call
  exact add (entry_growth entered) (exception caught)

theorem walk_growth {act : TemporalTypes.Action S} {n k count : Nat} {vs : List V}
    (each : ∀ {x w t}, act x w t → Growth w t count 0)
    (run : TemporalTypes.Walk act i n w k vs t) : Growth w t (vs.length * count) 0 := by
  induction run with
  | done => rw [List.length_nil,Nat.zero_mul]; exact unchanged _
  | more _ _ _ step _ ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact add (each step) ih

end JsProof.Test262.TemporalNumericComposition
