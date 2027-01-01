import FlowTemporalDistanceCanonical
import FlowTemporalDistanceSteps

/-!
Reconstruct concrete state for every syntactically admitted plain
statement. The compact computation determines the inline date payload.
The declaration writes a value into the lexical cell only after the
respective allocation has succeeded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDistanceComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalDistance (Action)
variable {xs ys : List Action} {x : Call}

open TemporalMove (Statement cal policy Scope)
open TemporalDay (Extension)
variable {start stop : Store} {s : Statement}

abbrev Image (S : Type) := Env × World S × Calendars

def initCell (k : Key) (value : V) (e : Env) (w : World S) (a : Calendars) : Option (Image S) := do
  let f ← e.initialize k value
  return (f,w,a)

def plain (r : Host) (c : Context) (start : Store) (e : Env) (w : World S) (a : Calendars) :
    Statement → Option (Image S)
  | .calendar => initCell cal (GeneratorMeta.str c.p.system.name) e w a
  | .options => initCell policy (.object w.heap.nodes.length)
      e (w.push (TemporalMerge.options r.prior.base) none) a
  | .date k y => do
    let v ← TemporalMove.make c start y
    let (i,u,l) ← build r c y v w a
    initCell k (.object i) e u l
  | _ => none

theorem initialized {k : Key} {value : V}
    (ok : TemporalDay.Initialized (.script strict) e k value f) :
    initCell k value e w a = some (f,w,a) :=
  Assign.bind_some_iff.mpr ⟨f,ok.init,rfl⟩

theorem plain_exact (strict : Bool) (domain : TemporalMatrix.allowed s)
    (ready : TemporalMove.State r.prior c start e w a)
    (scope : Scope start e (s :: TemporalDistance.outer xs))
    (step : TemporalMove.update c start s = some stop) :
    ∃ f t b, plain r c start e w a s = some (f,t,b) ∧
      Pass (TemporalMatrixComposition.statement strict r c e f s) w a t b ∧ Extension w a t b ∧
      Scope stop f (TemporalDistance.outer xs) ∧ TemporalMove.State r.prior c stop f t b := by
  cases s with
  | calendar =>
    cases step
    obtain ⟨f,t,b,⟨init,rfl,rfl⟩,ex,more,last⟩ := TemporalMove.calendarStep strict ready scope
    exact ⟨f,_,_,initialized init,check_iff.mpr ⟨initialize_iff.mpr init,rfl,rfl⟩,ex,more,last⟩
  | options =>
    cases step
    obtain ⟨f,t,b,⟨rfl,rfl,held,init⟩,ex,more,last⟩ := TemporalMove.optionsStep strict ready scope
    exact ⟨f,_,_,initialized init,capture_iff.mpr
      (after_iff.mpr ⟨push_iff.mpr ⟨rfl,rfl,rfl⟩,held,initialize_iff.mpr init⟩),ex,more,last⟩
  | date k y =>
    rw [TemporalMove.update] at step
    obtain ⟨v,make,step⟩ := Shift.unpack step
    cases step
    obtain ⟨i,t,b,created,valid,atI,ex⟩ := TemporalMove.made strict ready make
    obtain ⟨f,init,more,last⟩ := TemporalMove.bind (k:=k) (item:=.date v) (arg:=.object i)
      strict scope (ready.extend ex) rfl rfl ⟨valid,atI⟩
    refine ⟨f,t,b,?_,?_,ex,more,last⟩
    · rw [plain]
      exact Assign.bind_some_iff.mpr ⟨v,make,Assign.bind_some_iff.mpr
        ⟨_,built created,initialized init⟩⟩
    · rw [TemporalMatrixComposition.statement,choose_iff]
      exact ⟨i,choose_iff.mpr ⟨v,after_iff.mpr
        ⟨TemporalMatrixComposition.date_iff.mpr created,initialize_iff.mpr init⟩⟩⟩
  | duration | inspect | normal | rejected | roundTrip => contradiction

end JsProof.Test262.TemporalDistanceComposition
