import Test262TemporalPrecisionEnv

/-!
Every checked declaration allocates its own instance. Both orientations
of a comparison use named objects in that same heap. Retain the earlier
bindings and all prior heap nodes across the full list of operations.
The universal theorem also has a concrete pristine-realm witness.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecision
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open Precision (Fields Settings)

structure Context where
  family : Family
  since : Bool
  helper : Bool
  deriving Repr, Lean.ToExpr

def Context.site (c : Context) : Site :=
  ⟨c.family,if c.since then .since else .until⟩

inductive Instruction where
  | declare (name : String) (source : Source)
  | compare (receiver operand : String) (query : Query)
  deriving Repr, Lean.ToExpr

def Instruction.tests : Instruction → Bool
  | .compare .. => true
  | _ => false

def allowed (c : Context) (a b : Point) (q : Query) :=
  decide (a.offset = 0 ∧ b.offset = 0 ∧ a.payload.family = c.family ∧
    b.payload.family = c.family ∧ q.since = c.since ∧ q.expect.helperBit = c.helper)

def verifies (c : Context) (env : Env Point) : List Instruction → Bool
  | [] => true
  | .declare x src::tail =>
    match src.point with
    | none => false
    | some p => decide (src.family = c.family) && verifies c ((x,p)::env) tail
  | .compare x y q::tail =>
    match get x env,get y env with
    | some a,some b => allowed c a b q && test q a b && verifies c env tail
    | _,_ => false

inductive Runs (strict : Bool) (c : Context) (r : Realm) (fn : ObjectId) :
    Env ObjectId → List Instruction → World S → World S → Prop where
  | nil : Runs strict c r fn loc [] w w
  | declare : src.family = c.family → Built src p → Created r w p i t →
      Runs strict c r fn ((x,i)::loc) tail t z →
      Runs strict c r fn loc (.declare x src::tail) w z
  | compare : get x loc = some i → get y loc = some j →
      q.expect.helperBit = c.helper → TemporalDelta.site a q.since = c.site →
      Call strict r fn a b i j q w t → Runs strict c r fn loc tail t z →
      Runs strict c r fn loc (.compare x y q::tail) w z

variable {S : Type} {ctx : Context} {r : Realm} {fn : ObjectId}
  {w z : World S} {env : Env Point} {loc : Env ObjectId} {ls : List Instruction}

theorem runs (strict : Bool) (live : Live r ctx.site w) (clean : Pristine r fn w)
    (bound : Bound r w env loc) (ok : verifies ctx env ls = true) :
    ∃ z, Runs strict ctx r fn loc ls w z ∧ w.extendsHeap z := by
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
        obtain ⟨built,_,valid⟩ := built v
        obtain ⟨id,t,created,held,wt⟩ := TemporalRound.create r w valid
        obtain ⟨z,ran,tz⟩ := ih (live.preserved wt) (clean.more wt)
          (.cons held (bound.more wt)) ok.2
        exact ⟨_,.declare ok.1 built created ran,World.append wt tz⟩
    | compare x y q =>
      rw [verifies] at ok
      cases left : get x env <;> rw [left] at ok
      · cases ok
      cases right : get y env <;> rw [right] at ok
      · cases ok
      rename_i a b
      simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨ax,bx,fa,fb,m,h⟩,good⟩,later⟩ := ok
      obtain ⟨i,l,first⟩ := bound.fetch left
      obtain ⟨j,k,second⟩ := bound.fetch right
      have pair : TemporalDelta.Pair r w a b i j :=
        ⟨first,second,fa.trans fb.symm,ax,bx⟩
      have resolved : TemporalDelta.site a q.since = ctx.site := by
        rw [TemporalDelta.site,Context.site,fa,m]
      have here : Live r (TemporalDelta.site a q.since) w := resolved.symm ▸ live
      obtain ⟨t,step,wt⟩ := call strict here clean pair good
      obtain ⟨z,ran,tz⟩ := ih (live.preserved wt) (clean.more wt) (bound.more wt) later
      exact ⟨_,.compare l k h resolved step ran,World.append wt tz⟩

structure Program where
  family : Family
  since : Bool
  steps : List Instruction
  deriving Repr, Lean.ToExpr

def Program.context (p : Program) (helper : Bool) : Context := ⟨p.family,p.since,helper⟩

def check (helper : Bool) (p : Program) :=
  let c := p.context helper
  c.site.target.admitted && p.steps.any Instruction.tests && verifies c [] p.steps

def Verified (helper strict : Bool) (p : Program) :=
  let c := p.context helper
  c.site.target.Listed ∧ p.steps.any Instruction.tests = true ∧
    ∀ (S : Type) (r : Realm) fn (w : World S), Live r c.site w → Pristine r fn w →
      ∃ z, Runs strict c r fn [] p.steps w z ∧ w.extendsHeap z

theorem verified {helper p} (ok : check helper p = true) (strict : Bool) :
    Verified helper strict p := by
  simp only [check,Bool.and_eq_true] at ok
  exact ⟨TemporalBuiltin.listed ok.1.1,ok.1.2,fun _ _ _ _ h a => runs strict h a .nil ok.2⟩

theorem realized {helper strict p} (h : Verified helper strict p) :
    let c := p.context helper
    ∃ r fn, ∃ w z : World Unit, Live r c.site w ∧ Pristine r fn w ∧
      Runs strict c r fn [] p.steps w z ∧ w.extendsHeap z := by
  obtain ⟨r,fn,w,live,clean⟩ := witness (p.context helper).site
  obtain ⟨z,run,ext⟩ := h.2.2 _ _ _ w live clean
  exact ⟨_,_,_,_,live,clean,run,ext⟩

end JsProof.Test262.TemporalPrecision
