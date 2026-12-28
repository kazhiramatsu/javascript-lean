import Test262TemporalTypesOperands

/-!
Lift static argument checks to evaluation in every supported heap.
Each call allocates fresh arguments. No intermediate conversion can
silently disappear between two observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type} {w t : World S} {r : Realm} {s : Site} {e : TypeErrorInfo} {form : Form} {out : Stage}

theorem bag (clean : Clean r w) {xs} (ok : prepare s (.fields xs) = some out) :
    Prepared r s w (.fields xs) out := by
  obtain ⟨i,u,allocated,held,wu⟩ := made r w xs
  have now := clean.preserved wu
  rw [prepare] at ok
  split at ok
  · next delta =>
    split at ok
    · next valid =>
      cases ok
      obtain ⟨v,amount,uv⟩ := toDuration held now valid
      exact ⟨_,_,_,.amount delta allocated amount,wu,uv⟩
    · cases ok
  split at ok
  · next choices =>
    obtain ⟨op,kind,scope⟩ := choices
    exact ⟨_,_,_,.calendar op kind scope allocated held.2 (access held now ok),wu,World.unchanged _⟩
  · cases ok

theorem pair (clean : Clean r w) {a b} (ok : prepare s (.pair a b) = some out) :
    Prepared r s w (.pair a b) out := by
  rw [prepare] at ok
  split at ok
  · next valid =>
    cases ok
    obtain ⟨op,family,one,two⟩ := valid
    obtain ⟨i,t,first,x,wt⟩ := made r w a
    obtain ⟨j,u,second,y,tu⟩ := made r t b
    have wu := World.append wt tu
    have current := clean.preserved wu
    obtain ⟨v,d,uv⟩ := toDuration (x.preserved tu) current one
    obtain ⟨z,e,vz⟩ := toDuration (y.preserved uv) (current.preserved uv) two
    exact ⟨_,_,_,.compare op family first second d e,wu,World.append uv vz⟩
  · cases ok

theorem prepared (clean : Clean r w) (ok : prepare s form = some out) : Prepared r s w form out := by
  cases form with
  | none =>
    rw [prepare] at ok
    split at ok
    · next good => cases ok; exact ⟨_,_,_,.bare good,World.unchanged _,World.unchanged _⟩
    · cases ok
  | instanceArg => exact branded _ _ ok
  | text => exact primitive _ _ ok
  | fields => exact bag clean ok
  | pair => exact pair clean ok

end JsProof.Test262.TemporalTypes
