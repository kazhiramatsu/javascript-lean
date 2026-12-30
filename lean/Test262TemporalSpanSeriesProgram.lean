import Test262TemporalSpanSeriesCall

/-!
A single persistent realm executes all declarations and calls. Named
bindings refer to their actual allocations throughout later steps.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSpanSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.Options (Measure Field Step)
open TemporalPrecision (Bag Pristine Inspect Seen Bound)
open Objects.Temporal.SpanSeries (Units Request)
open GeneratorMeta (V)
open TemporalPrecision (Env get Context)
open TemporalShiftSeries (Host Api)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
inductive Instruction where
  | declare (name : String) (source : Source)
  | compare (receiver : String) (operand : Operand) (query : Query)
  deriving Repr, Lean.ToExpr

def Instruction.tests : Instruction → Bool
  | .compare .. => true
  | _ => false

def allowed (c : Context) (a b : Point) (q : Query) :=
  decide (a.payload.family = c.family ∧
    b.payload.family = c.family ∧ q.since = c.since)

def verifies (c : Context) (env : Env Point) : List Instruction → Bool
  | [] => true
  | .declare x src::tail =>
    match src.point with
    | none => false
    | some p => decide (src.family = c.family ∧ p.payload.family = c.family) && verifies c ((x,p)::env) tail
  | .compare x y q::tail =>
    match get x env,y.eval env with
    | some a,some b => allowed c a b q && test q a b && verifies c env tail
    | _,_ => false

inductive Runs (strict : Bool) (c : Context) (m : Host) (fn : ObjectId) :
    Env ObjectId → List Instruction → World S → World S → Prop where
  | nil : Runs strict c m fn loc [] w w
  | declare : src.family = c.family → Path strict m w src → Built src p → Created m.base w p i t →
      Runs strict c m fn ((x,i)::loc) tail t z →
      Runs strict c m fn loc (.declare x src::tail) w z
  | compare : TemporalPrecision.get x loc = some i →
      TemporalDelta.site a q.since = c.site →
      Call strict m.base fn a b i loc y value q w t → Runs strict c m fn loc tail t z →
      Runs strict c m fn loc (.compare x y q::tail) w z

variable {S : Type} {w : World S} {m : Host} {fn : ObjectId}
  {ctx : Context} {env : Env Point} {loc : Env ObjectId} {ls : List Instruction}

theorem runs (strict : Bool) (h : Home m fn ctx w)
    (bound : Bound m.base w env loc) (ok : verifies ctx env ls = true) :
    ∃ z, Runs strict ctx m fn loc ls w z ∧ w.extendsHeap z := by
  induction ls generalizing w env loc with
  | nil => exact ⟨w,.nil,World.unchanged _⟩
  | cons head tail ih =>
    cases head with
    | declare x src =>
      rw [verifies] at ok
      cases v : src.point with
      | none => rw [v] at ok; cases ok
      | some p =>
        simp only [v,Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨data,valid⟩ := built v
        have api : Api m src.family w := ok.1.1.symm ▸ h.source
        obtain ⟨id,t,created,held,wt⟩ := TemporalRound.create m.base w valid
        obtain ⟨z,ran,tz⟩ := ih (h.keep wt)
          (.cons held (bound.more wt)) ok.2
        exact ⟨_,.declare ok.1.1 (path api strict) data created ran,World.append wt tz⟩
    | compare x y q =>
      rw [verifies] at ok
      cases left : get x env <;> rw [left] at ok
      · cases ok
      cases right : y.eval env <;> rw [right] at ok
      · cases ok
      rename_i a b
      simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨fa,fb,method⟩,good⟩,later⟩ := ok
      obtain ⟨i,l,first⟩ := bound.fetch left
      obtain ⟨x,value,valid⟩ := operand bound right
      have resolved : TemporalDelta.site a q.since = ctx.site := by
        rw [TemporalDelta.site,Context.site,fa,method]
      have here : Live m.base (TemporalDelta.site a q.since) w := resolved.symm ▸ h.live
      obtain ⟨t,step,wt⟩ := call strict here h.clean first value valid good
      obtain ⟨z,ran,tz⟩ := ih (h.keep wt) (bound.more wt) later
      exact ⟨_,.compare l resolved step ran,World.append wt tz⟩

end JsProof.Test262.TemporalSpanSeries
