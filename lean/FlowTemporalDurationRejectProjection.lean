import FlowTemporalDurationRejectNumber

/-!
Fields in the legacy rejection relation are existential. Reconstruct
only the keys read by the algorithm, in operation order. Extra fields
and later entries hidden by an earlier entry are immaterial.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationRejectComposition
open Objects Objects.Temporal TemporalDurationReject
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z m : World S} {r : Realm} {e : TypeErrorInfo}
  {i j fn : ObjectId} {strict : Bool} {f : Fault} {c : TemporalDurationReject.Call}
  {xs ys : Fields} {ks : List Part} {k : Part} {x : V} {v : Option Scalar} {d : Duration}
  {a : Shape} {arg : Argument} {opt : Option Text} {p : TemporalDurationReject.Program}

open TemporalDurationReject (get)
variable {other : Part}

def Agree (ks : List Part) (xs ys : Fields) : Prop :=
  ∀ k ∈ ks, get k xs = get k ys

def put (k : Part) : Option Scalar → Fields → Fields
  | none,rest => rest
  | some n,rest => (k.name,n)::rest

theorem put_own (absent : get k xs = none) : get k (put k v xs) = v := by
  cases v with
  | none => exact absent
  | some => rw [put,TemporalDurationReject.get,ite_eq_left (show k.key = key k.name from rfl)]

theorem put_other (different : other ≠ k) : get other (put k v xs) = get other xs := by
  cases v with
  | none => rfl
  | some => rw [put,TemporalDurationReject.get,ite_eq_right
      (show other.key ≠ key k.name from TemporalTypes.apart different)]

theorem extend_agree (absent : get k ys = none) (agreed : Agree ks xs ys)
    (fresh : k ∉ ks) : Agree (k::ks) xs (put k (get k xs) ys) := by
  intro p mem
  cases mem with
  | head => exact (put_own absent).symm
  | tail _ stay =>
    have ne : p ≠ k := fun eq => fresh (eq ▸ stay)
    rw [put_other ne]
    exact agreed p stay

theorem access_transfer (h : Access w j xs ks) (eq : Agree ks xs ys) :
    Access w j ys ks := by
  induction h with
  | done => exact .done
  | @more k tail read converted _ ih =>
    have same := eq k (.head _)
    exact .more (same ▸ read) (same ▸ converted) (ih (fun a m => eq a (.tail _ m)))

theorem present_transfer (eq : Agree ks xs ys) : AnyField xs ks ↔ AnyField ys ks := by
  refine exists_congr fun k => and_congr_right fun m => ?_
  rw [eq k m]

theorem duration_unique : durationKeys.Nodup := by decide

theorem merged (d : Duration) (eq : Agree durationKeys xs ys) : merge d xs = merge d ys := by
  have component_eq : ∀ (p : Part) (n : Int), p ∈ durationKeys →
      component xs p n = component ys p n := by
    intro p n mem
    rw [component,component,eq p mem]
  unfold merge
  rw [component_eq .years _ (by decide),component_eq .months _ (by decide),
    component_eq .weeks _ (by decide),component_eq .days _ (by decide),
    component_eq .hours _ (by decide),component_eq .minutes _ (by decide),
    component_eq .seconds _ (by decide),component_eq .milliseconds _ (by decide),
    component_eq .microseconds _ (by decide),component_eq .nanoseconds _ (by decide)]

theorem invalid_transfer (eq : Agree durationKeys xs ys) (bad : Invalid d xs f) :
    Invalid d ys f := by
  cases bad with
  | missing no => exact .missing (fun live => no ((present_transfer eq).mpr live))
  | range live invalid =>
    rw [merged d eq] at invalid
    exact .range ((present_transfer eq).mp live) invalid

end JsProof.Test262.TemporalDurationRejectComposition
