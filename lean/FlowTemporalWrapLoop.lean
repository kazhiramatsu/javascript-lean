import FlowTemporalWrapCalls

/-!
Each yield creates a fresh, immutable binding. A finite block
contains the complete sequence of calls for the chosen label.
After the two labels, a final next must observe done.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrapComposition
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
open TemporalWrap (Block Assertion)
variable {xs ys : List Assertion} {q : Block} {qs rs : List Block}

open TemporalMoveComposition (declarations constants_iff)
open TemporalMatrixComposition (loop loop_iff Implements)
open TemporalWrap (unitKey cell units)

def iteration (strict : Bool) (r : Host) (c : Context) (e : Env) (xs : List Assertion)
    (msg : Text) : Plan S :=
  choose fun g =>
  before (fun _ _ => TemporalPlans.Trace (declarations strict .constant [unitKey]) e () g) <|
    choose fun f =>
    before (fun _ _ => Initialize strict g unitKey (cell msg) f ∧
        ∀ v, f.assign (.script strict) unitKey v = none)
      (calls strict true r c f msg xs)

theorem iteration_iff :
    Implements (S:=S) (iteration strict r c e xs) (TemporalWrap.Iteration strict r c e xs) := by
  intro label w a t b
  rw [iteration,choose_iff]
  constructor
  · rintro ⟨g,one⟩
    rw [before_iff,constants_iff,choose_iff] at one
    obtain ⟨decl,f,rest⟩ := one
    rw [before_iff,initialize_iff,calls_iff] at rest
    obtain ⟨⟨init,locked⟩,reads,done⟩ := rest
    exact ⟨g,f,decl,init,reads rfl,locked,done⟩
  · rintro ⟨g,f,decl,init,reads,locked,done⟩
    exact ⟨g,before_iff.mpr ⟨constants_iff.mpr decl,choose_iff.mpr ⟨f,
      before_iff.mpr ⟨⟨initialize_iff.mpr init,locked⟩,calls_iff.mpr ⟨fun _ => reads,done⟩⟩⟩⟩⟩

def repeated (strict : Bool) (r : Host) (c : Context) (e : Env) (xs : List Assertion) : Plan S :=
  choose fun i =>
    seq (array r.prior (units.map cell) i)
      (loop r i cell (iteration strict r c e xs) units)

theorem repeated_iff :
    Pass (repeated strict r c e xs) w a t b ↔ TemporalWrap.Repeated strict r c e xs w a t b := by
  rw [repeated,choose_iff]
  constructor
  · rintro ⟨i,run⟩
    obtain ⟨u,l,table,iter⟩ := seq_iff.mp run
    obtain ⟨made,rfl⟩ := array_iff.mp table
    exact ⟨i,u,made,(loop_iff iteration_iff).mp iter⟩
  · rintro ⟨i,u,made,iter⟩
    exact ⟨i,seq_iff.mpr ⟨u,_,array_iff.mpr ⟨made,rfl⟩,(loop_iff iteration_iff).mpr iter⟩⟩

end JsProof.Test262.TemporalWrapComposition
