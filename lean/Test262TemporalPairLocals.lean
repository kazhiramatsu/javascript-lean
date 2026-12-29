import Test262TemporalPairMutable

/-!
All four steps use one body environment. The result starts in the
temporal dead zone and survives the second destructuring until the
second duration has been computed. The final result is an assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPair
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready Entry)
open TemporalBoundary (num)
open GeneratorMeta (ascii)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


namespace Locals

def fields (ym : Bool) (x : Sample) : List V :=
  let d := x.amount
  if ym then [num d.years,num d.months,.primitive (.text x.message)]
  else [num d.years,num d.months,num d.weeks,num d.days,.primitive (.text x.message)]

theorem values (c : Context) (x : Sample) :
    x.values c = fields (c.p.kind == .yearMonth) x := by
  unfold Sample.values fields
  dsimp only
  split <;> rfl

def populate (ym : Bool) (e : Env) (x : Sample) :=
  put e (patternKeys ym) (fields ym x)

def storeResult (e : Env) (i : ObjectId) := update e (key "result") (.object i)

def Reads (strict ym : Bool) (e : Env) (x : Sample) (i : ObjectId) :=
  e.read (.script strict) (key "result") = some (.object i) ∧
  (patternKeys ym).map (e.read (.script strict)) = (fields ym x).map some

variable (strict ym : Bool) (target : Object) (x y : Sample) (i j : ObjectId)

theorem openAll : Opens strict ⟨target,[]⟩ (keys ym) (start ym target) := by
  cases ym <;> repeat' first | exact .done | refine .next rfl ?_

theorem bind : Writes strict true (start ym target) (patternKeys ym) (fields ym x)
    (populate ym (start ym target) x) := by
  cases ym <;> repeat' first | exact .done | refine .next rfl ?_

def firstFields (ym : Bool) (target : Object) (x : Sample) := populate ym (start ym target) x
def firstResult (ym : Bool) (target : Object) (x : Sample) (i : ObjectId) := storeResult (firstFields ym target x) i
def secondFields (ym : Bool) (target : Object) (x y : Sample) (i : ObjectId) :=
  populate ym (firstResult ym target x i) y

theorem unreadable : (firstFields ym target x).read (.script strict) (key "result") = none := by
  cases ym <;> rfl

theorem first : (firstFields ym target x).initialize (key "result") (.object i) = some (firstResult ym target x i) ∧
    Reads strict ym (firstResult ym target x i) x i := by
  cases ym <;> exact ⟨rfl,rfl,rfl⟩

theorem change : Writes strict false (firstResult ym target x i) (patternKeys ym) (fields ym y)
    (secondFields ym target x y i) := by
  cases ym <;> repeat' first | exact .done | refine .next rfl ?_

theorem second : (secondFields ym target x y i).read (.script strict) (key "result") = some (.object i) ∧
    (secondFields ym target x y i).assign (.script strict) (key "result") (.object j) =
      some (storeResult (secondFields ym target x y i) j) ∧
    Reads strict ym (storeResult (secondFields ym target x y i) j) y j := by
  cases ym <;> exact ⟨rfl,rfl,rfl,rfl⟩

end Locals

end JsProof.Test262.TemporalPair
