import FlowTemporalZoneCursor

/-!
Each source form has its own loop plan, including literal construction
for the two array forms. Projection composes with every modeled body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneComposition
open Objects Objects.Temporal
open Values (Text Number)
open TemporalZone (Expected Form Action Zones)
open Objects.Temporal.ZoneString (Zone Verdict label)
open GeneratorMeta (V key ascii num)
open TemporalInvalid (text)
open Flow (Runs)
variable {S A B : Type} {w t u h : World S} {i j k n m : Nat}
  {zs zt zu : Zones} {r : TemporalInvalid.Realm} {strict : Bool} {global : Object}
  {x y : Text} {xs ys : List Text} {z : Zone}
open TemporalInfinity (Series Sequence ForEach Step element)
variable {body : A → Plan S} {act : Step S A} {as bs : List A}


open TemporalStringLoop (pull)
open TemporalInvalidComposition (array array_iff array_preserves)
open TemporalOffset (ArrayLiteral Walk)
variable {bodyText : Text → Plan S} {op : Step S Text} {form : Form}

theorem walk_append : Trace (walk bodyText j n k (xs ++ ys)) w zs () t zt ↔
    ∃ u zu, Trace (series (pull j n) bodyText k xs) w zs () u zu ∧
      Trace (walk bodyText j n (k+xs.length) ys) u zu () t zt := by
  rw [walk_end,series_append,List.length_append,← Nat.add_assoc]
  constructor
  · rintro ⟨⟨_,_,left,right⟩,last⟩
    exact ⟨_,_,left,walk_end.mpr ⟨right,last⟩⟩
  · rintro ⟨_,_,left,right⟩
    obtain ⟨next,last⟩ := walk_end.mp right
    exact ⟨⟨_,_,left,next⟩,last⟩

def loop (r : TemporalInvalid.Realm) (body : Text → Plan S) (xs : List Text) : Form → Plan S
  | .standalone => plain body xs
  | .each => each r body xs
  | .forOf => (lift (array r (xs.map TemporalInvalid.Row.single))).bind fun j =>
      walk body j xs.length 0 xs

def Loop (r : TemporalInvalid.Realm) (op : Step S Text) (xs : List Text) (form : Form)
    (w t : World S) :=
  match form with
  | .standalone => Sequence op xs w t
  | .each => ForEach r text op xs w t
  | .forOf => ∃ j u, ArrayLiteral r w xs j u ∧ Walk op j xs.length u 0 xs t

theorem loop_iff (ok : ∀ x, Models (bodyText x) (op x)) :
    Models (loop r bodyText xs form) (Loop r op xs form) := by
  cases form with
  | standalone => exact plain_iff ok
  | each => exact each_iff ok
  | forOf =>
    constructor
    · intro w zs t zt run
      obtain ⟨j,u,_,made,rest⟩ := bind_iff.mp run
      obtain ⟨arr,rfl⟩ := lift_iff.mp made
      have proof := array_iff.mp arr
      obtain ⟨steps,ext⟩ := (walk_iff ok).sound rest
      exact ⟨⟨j,u,proof,steps⟩,chain (unchangedLabels (array_preserves proof) _) ext⟩
    · intro w zs t h
      obtain ⟨j,u,made,steps⟩ := h
      obtain ⟨zt,run⟩ := (walk_iff ok).complete (zs:=zs) steps
      exact ⟨zt,bind_iff.mpr ⟨j,u,zs,lift_iff.mpr ⟨array_iff.mpr made,rfl⟩,run⟩⟩

end JsProof.Test262.TemporalZoneComposition
