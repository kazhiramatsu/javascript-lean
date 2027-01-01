import FlowTemporalDistanceProjection
import Test262TemporalWrap

/-!
Instantiate lexical bindings for the prelude and again for every
local block. Each block starts from the outer environment while its
heap includes all previous calls.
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

abbrev Plan := TemporalDense.Program

open TemporalMove (Statement names)
open TemporalMoveComposition (declarations constants_iff)
open TemporalMatrixComposition (setup setup_iff)
open TemporalWrap (header)

def declare (strict : Bool) (r : Host) (c : Context) (e : Env) (ds : List Statement)
    (f : Env) : Plan S :=
  choose fun g =>
    before (fun _ _ => TemporalPlans.Trace (declarations strict .constant (names ds)) e () g)
      (setup strict r c g ds f)

def prelude (strict opt : Bool) (r : Host) (c : Context) (target : Object) (f : Env) : Plan S :=
  declare strict r c ⟨target,[]⟩ (header opt) f

theorem prelude_iff :
    Pass (prelude strict opt r c target f) w a t b ↔
      TemporalWrap.Prelude strict opt r c target w a f t b := by
  have domain : (header opt).all TemporalMatrix.allowed := by cases opt <;> rfl
  rw [prelude,declare,choose_iff]
  exact exists_congr fun _ => before_iff.trans (and_congr constants_iff (setup_iff domain))

theorem declared_iff :
    Pass (declare strict r c e q.locals f) w a t b ↔
      TemporalWrap.Declared strict r c e w a q f t b := by
  rw [declare,choose_iff]
  exact exists_congr fun _ => before_iff.trans
    (and_congr constants_iff (setup_iff (TemporalWrap.locals q.dates)))

end JsProof.Test262.TemporalWrapComposition
