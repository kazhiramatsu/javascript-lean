import Test262RegExpBracedGenerated

/-! Literal and constructor sites use their unmodified source. The
symbolic site runs the proved allocation transport from the shorter
term to the full input and keeps the full source in the conclusion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
namespace JsProof.Test262.RegExpBraced
open Objects
open Values (Text Number Datum)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (Pattern Class Member Code AnswerId)
open RegExpRawUnits (Rule code inspect Inspected inspected)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpMatch (Lookup)
open RegExpModifier (ctorName)
open RegExpLine (evalName)
open Objects.Compound.Power (Engine ExactAt)

inductive Origin where
  | literal (src : Text)
  | construct (body : Text)
  | generated (f : Frame)
  deriving Lean.ToExpr

def Origin.raw : Origin → RegExpRawUnits.Source
  | .literal src => .literal src
  | .construct body => .construct body [117]
  | .generated f => f.origin extra

def launch (r : Realm) (o : Origin) : Option (Rule × ObjectId × Realm) := do
  let x ← match o with
    | .generated f => if f.authorized r then some (rx f.box 0) else none
    | _ => o.raw.read r.heap
  createRx language r x

def Opened (engine : Engine) (r : Realm) (o : Origin) (p : Rule) (i : ObjectId) (u : Realm) :=
  (match o with
    | .generated f => f.Generated engine
    | _ => True) ∧
  ∃ x, RegExpRawUnits.Read r o.raw x ∧ Entered language r x p i u ∧
    Compiled x.pattern x.flags p

theorem opened (ok : launch r o = some (p,i,u)) (exact : ExactAt engine 2 24) :
    Opened engine r o p i u := by
  cases o with
  | literal src =>
    obtain ⟨x,read,called⟩ := Assign.bind_some_iff.mp ok
    have h := entered (m := language) (r := r) (x := x) called
    exact ⟨trivial,x,RegExpRawUnits.source_read read,h,decoded h⟩
  | construct body =>
    obtain ⟨x,read,called⟩ := Assign.bind_some_iff.mp ok
    have h := entered (m := language) (r := r) (x := x) called
    exact ⟨trivial,x,RegExpRawUnits.source_read read,h,decoded h⟩
  | generated f =>
    change (if f.authorized r then createRx language r (rx f.box 0)
      else none) = some (p,i,u) at ok
    split at ok
    next allowed =>
      have eq := created (n := extra) r f.box (by decide)
      have h := entered (eq.trans ok)
      exact ⟨generated f exact,_,identified f allowed,h,decoded h⟩
    next => cases ok

end JsProof.Test262.RegExpBraced
