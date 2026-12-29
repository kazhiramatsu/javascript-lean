import Test262TemporalDistanceRealm

/-!
A literal with one own largestUnit. Read the other fields through the
ordinary prototype, validating both units only after the four Gets.
The accepted text determines the unit used by calendar arithmetic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDistance
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Store State seek storedDate Scope)
open Options (Measure)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

open TemporalMove (Operand left receiver Receiver)
open TemporalOptions (Request)
open TemporalMerge (put)
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {d : Amount} {i j : ObjectId} {v z : DateValue}
  {strict : Bool} {x : Text} {unit : Measure}

def request : Request := ⟨.largestUnit,.literal⟩

def settings (f : Family) (x : Text) : Option Measure := do
  let steps ← Options.readOrder .difference f
  guard (steps.all (fun s => decide (s.check .difference (request.lookup x) = .next)))
  Options.unitName x

inductive Reads (w : World S) (j : ObjectId) (x : Text) :
    List Options.Step → List Options.Field → Prop where
  | nil : Reads w j x [] []
  | next {s tail ks} : TemporalOptions.Access w j (request.lookup x) s →
      s.check .difference (request.lookup x) = .next →
      Reads w j x tail ks → Reads w j x (s::tail) (TemporalOptions.logRead s ks)

theorem reads {steps : List Options.Step}
    (seen : ∀ k, TemporalOptions.Visible w j (request.lookup x) k)
    (ok : steps.all (fun s => decide (s.check .difference (request.lookup x) = .next)) = true) :
    Reads w j x steps (Options.untilError .difference (request.lookup x) steps) := by
  induction steps with
  | nil => exact .nil
  | cons s ss ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [TemporalOptions.until_cons,ite_eq_left ok.1]
    exact .next (TemporalOptions.access seen s) ok.1 (ih ok.2)

def Checked (w : World S) (j : ObjectId) (f : Family) (x : Text) (unit : Measure) :=
  Options.unitName x = some unit ∧
  ∃ steps, Options.readOrder .difference f = some steps ∧
    Reads w j x steps (Options.untilError .difference (request.lookup x) steps)

theorem checked {family : Family}
    (clean : TemporalOptions.Clean r.base w)
    (node : w.heap.node j = some (request.bag r.base x))
    (ok : settings family x = some unit) : Checked w j family x unit := by
  unfold settings at ok
  obtain ⟨steps,order,ok⟩ := Shift.unpack ok
  obtain ⟨_,all,ok⟩ := Shift.unpack ok
  exact ⟨ok,steps,order,reads (TemporalOptions.visible clean node) (Shift.requireTrue all)⟩

structure Call where
  first : Operand Start
  second : Operand Start
  largest : Text
  expected : Amount
  deriving Lean.ToExpr

def Call.args (call : Call) :=
  call.expected.duration.fields.map TemporalConstruct.Literal.integer

def evaluate (c : Context) (v z : DateValue) (call : Call) : Option Amount := do
  let u ← settings c.p.kind.family call.largest
  let out ← Difference.compute c.p.system c.p.kind c.sub v z u
  guard (TemporalHelpers.check (.duration out.duration) .duration call.args)
  return out

def compute (c : Context) (st : Store) (call : Call) : Option Amount := do
  evaluate c (← left c st call.first) (← left c st call.second) call

end JsProof.Test262.TemporalDistance
