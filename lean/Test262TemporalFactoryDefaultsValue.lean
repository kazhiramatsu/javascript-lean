import Test262TemporalFactoryDefaultsRead

/-!
From a branded argument use the validated internal payload. Parse ISO inputs with their requested goal. For a property bag read each relevant key in order, including absent properties. Numeric month-day bags need a year to determine the constraint before switching to the ISO reference year.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryDefaults
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live)
open TemporalTypes (Bag Part Atom Clean)
open TemporalDefault (Expect)
open TemporalOverflow (Item Held Backed factoryOK)
open TemporalInlineOptions (Parents)
open Constrain (Form)
open TemporalHelpers (Helper)
variable {S : Type} {w t u z : World S} {f : Family} {i j k func : ObjectId} {v : Payload}
variable {r : Realm} {strict : Bool} {x : Item} {y : V} {b : Bag}

open TemporalTypes (lookup admissible order scan)
open TemporalDefault (dateKeys initial patch)
open TemporalAccessor (Source)

def required (f : Family) (xs : Bag) :=
  match f with
  | .monthDay => (TemporalTypes.lookup .year xs).isSome && TemporalDefault.complete xs f
  | .zonedDateTime => TemporalOverflow.complete f xs
  | _ => TemporalDefault.complete xs f

def keys (f : Family) :=
  match f with
  | .monthDay => Part.year :: dateKeys f
  | .zonedDateTime => Part.timeZone :: dateKeys f
  | _ => dateKeys f

def acceptable (f : Family) (xs : Bag) :=
  admissible (keys f) xs && required f xs &&
  decide (scan xs (order false f) = some .proceed)

def value (f : Family) : Item → Option Payload
  | .temporal a => if a.family = f then a.evaluate else none
  | .text s => (Source.fromISO f s).evaluate
  | .fields xs =>
    if acceptable f xs then Constrain.finish f (patch xs initial) else none

structure Regulated (f : Family) (xs : Bag) (v : Payload) : Prop where
  unique : admissible (keys f) xs
  present : required f xs
  converted : scan xs (order false f) = some .proceed
  constrained : Constrain.Returned f (patch xs initial) v

inductive ValueOf (f : Family) : Item → Payload → Prop where
  | brand {v : _} {a : Input} : a.family = f → a.Valid v → ValueOf f (.temporal a) v
  | iso {v s : _} : ISO.Parsed f s ⟨v,.utc⟩ → ValueOf f (.text s) v
  | fields {v b : _} : Regulated f b v → ValueOf f (.fields b) v

theorem computes (ok : value f x = some v) : ValueOf f x v := by
  cases x with
  | temporal a =>
    rw [value] at ok
    split at ok
    · exact .brand (by assumption) (TemporalConstruct.valid ok)
    · cases ok
  | text s =>
    cases TemporalAccessor.converted (x := .fromISO f s) ok with
    | iso h => exact .iso h
  | fields xs =>
    rw [value] at ok
    split at ok
    · next good =>
      simp only [acceptable,Bool.and_eq_true,decide_eq_true_eq] at good
      exact .fields ⟨good.1.1,good.1.2,good.2,Constrain.returned_iff.mp ok⟩
    · cases ok

def Accessed (r : Realm) (w : World S) (f : Family) (x : Item) (y : V) :=
  Held r w x y ∧ ∀ xs, x = .fields xs → ∃ n, y = .object n ∧
    TemporalTypes.Access w n xs (order false f) .proceed

theorem access (held : Held r w x y) (clean : Clean r w) (ok : ValueOf f x v) :
    Accessed r w f x y := by
  refine ⟨held,?_⟩
  intro xs eq
  subst x
  cases held with
  | record h =>
    cases ok with
    | fields reg => exact ⟨_,rfl,TemporalTypes.access h clean reg.converted⟩

end JsProof.Test262.TemporalFactoryDefaults
