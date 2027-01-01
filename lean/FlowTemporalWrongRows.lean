import FlowTemporalWrongSample
import FlowTemporalCalendarMaterial
import FlowTemporalFutureCells

/-!
Prepare labeled rows in source order. Allocate the label wrapper immediately
after each sample, before evaluating the next row. Count fresh object and
symbol identities independently, even when their textual labels coincide.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrongComposition
open Objects Objects.Temporal TemporalWrong
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Part Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open Like (Target Route)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v opt : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j fn getter ctor : ObjectId} {a : Attempt}
  {strict dynamic enabled : Bool} {p : TemporalWrong.Program} {g : Group}
  {route : Route} {target : Target} {k : Part} {fields : List Part} {fault : Fault}
  {xs ys : List Attempt} {vs : List V} {rows : List Row} {label : Text}


open TemporalFutureComposition (Growth add wrap_growth unchanged)
open TemporalCalendarComposition (tuple tuple_iff)

def evaluate (r : Realm) : List Row → Code S (List V)
  | [] => .done []
  | row::tail => (make r row.sample).bind fun value =>
      (tuple r value (some row.label)).bind fun cell =>
        (evaluate r tail).bind fun more => .done (cell::more)

theorem evaluate_iff :
    Runs sys (evaluate r rows) w vs t ↔ Evaluate r w rows vs t := by
  induction rows generalizing w vs with
  | nil =>
    constructor
    · intro run
      cases run
      exact .empty
    · intro ok
      cases ok
      exact .done
  | cons row tail ih =>
    constructor
    · intro run
      obtain ⟨_,_,made,rest⟩ := Runs.bind_iff.mp run
      obtain ⟨_,_,paired,rest⟩ := Runs.bind_iff.mp rest
      obtain ⟨_,_,more,done⟩ := Runs.bind_iff.mp rest
      cases done
      exact .cons (make_iff.mp made) (tuple_iff.mp paired) (ih.mp more)
    · intro ok
      cases ok with
      | cons made paired more =>
        exact Runs.bind_iff.mpr ⟨_,_,make_iff.mpr made,Runs.bind_iff.mpr
          ⟨_,_,tuple_iff.mpr paired,Runs.bind_iff.mpr ⟨_,_,ih.mpr more,.done⟩⟩⟩

def rowObjects : List Row → Nat
  | [] => 0
  | row::tail => objects row.sample + 1 + rowObjects tail

def rowSymbols : List Row → Nat
  | [] => 0
  | row::tail => symbols row.sample + rowSymbols tail

theorem evaluate_growth (ok : Evaluate r w rows vs t) :
    vs.length = rows.length ∧ Growth w t (rowObjects rows) (rowSymbols rows) := by
  induction ok with
  | empty => exact ⟨rfl,unchanged _⟩
  | cons made paired _ ih =>
    exact ⟨congrArg Nat.succ ih.1,add (add (sample_growth made) (wrap_growth paired)) ih.2⟩

end JsProof.Test262.TemporalWrongComposition
