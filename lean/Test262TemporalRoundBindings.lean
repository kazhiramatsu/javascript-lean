import Test262TemporalRoundTable

/-!
Materialize both the outer pair and its expected value before the
first call. A BigInt is stored directly. Helper inputs are dense
arrays of distinct length, with the original entries and no padding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.TemporalRound
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open TemporalOptions (Clean Visible fieldKey)
open TemporalConstruct (Input Literal)
open Rounding (Mode)
open GeneratorMeta (V key ascii unpack guarded)
open Values (Text)

variable {S : Type} {w v z : World S} {r : Realm} {i j : ObjectId} {f : Family}
  {m : Mode} {u : Objects.Temporal.Options.Measure} {strict : Bool}
open TemporalTypes (Available)

def Expect.small : Expect → Bool
  | .epoch _ => true
  | .fields xs => decide (xs.length ≤ Arrays.maxLength)

def ValueBuilt (r : Realm) (w : World S) (y : V) (t : World S) : Expect → Prop
  | .epoch n => y = .primitive (.big n) ∧ w = t
  | .fields xs => ∃ j, y = .object j ∧ TemporalTypes.Literal r w (xs.map Literal.value) j t

def ValueSeen (w : World S) (y : V) : Expect → Prop
  | .epoch n => y = .primitive (.big n)
  | .fields xs => ∃ j, y = .object j ∧ Available w j xs.length 0 (xs.map Literal.value)

theorem value (r : Realm) (w : World S) {e : Expect} (ok : e.small = true) :
    ∃ y v, ValueBuilt r w y v e ∧ w.extendsHeap v ∧
      ∀ z, v.extendsHeap z → ValueSeen z y e := by
  cases e with
  | epoch n => exact ⟨_,_,⟨rfl,rfl⟩,World.unchanged _,fun _ _ => rfl⟩
  | fields xs =>
    have len : (xs.map Literal.value).length ≤ Arrays.maxLength := by
      rw [List.length_map]
      exact of_decide_eq_true ok
    obtain ⟨a,v,init,items,wv⟩ := TemporalTypes.literal r w len
    rw [List.length_map] at items
    exact ⟨_,_,⟨a,rfl,init⟩,wv,fun _ e => ⟨a,rfl,items.later e⟩⟩

def pair (x : Row) (y : V) : List V := [.primitive (.text x.unit),y]

def rowWrite (r : Realm) (x : Row) (w : World S) (ref : V) (z : World S) :=
  ∃ y v a, ValueBuilt r w y v x.target ∧ TemporalTypes.Literal r v (pair x y) a z ∧
    ref = .object a

def rowView (w : World S) (x : Row) (ref : V) :=
  ∃ a y, ref = .object a ∧ Available w a 2 0 (pair x y) ∧ ValueSeen w y x.target

theorem entries (r : Realm) {xs : List Row}
    (ok : ∀ x, x ∈ xs → x.target.small = true) :
    Prepare (S := S) (rowWrite r) rowView xs := by
  intro x mem w
  obtain ⟨y,v,built,wv,seen⟩ := value r w (ok x mem)
  have small : (pair x y).length ≤ Arrays.maxLength := by change 2 ≤ _; decide
  obtain ⟨a,z,init,items,vz⟩ := TemporalTypes.literal r v small
  refine ⟨_,_,⟨y,v,a,built,init,rfl⟩,World.append wv vz,?_⟩
  exact fun _ endStep => ⟨a,y,rfl,items.later endStep,seen _ (World.append vz endStep)⟩

end JsProof.Test262.TemporalRound
