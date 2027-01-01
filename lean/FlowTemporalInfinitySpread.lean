import Test262TemporalInfinity
import FlowTemporalInvalidArray

/-!
Realize the universal read obligation attached to an ordinary spread
source over the finite set of Temporal part names. These checks certify
the source snapshot, including absent keys. They are not a claim that a
JavaScript spread invokes getters for absent properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInfinityComposition
open Objects Objects.Temporal TemporalInfinity
open TemporalInvalid (Site Live Ready)
open TemporalTypes (Part Bag)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open NumberHook (Hook Log)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {r : TemporalInvalid.Realm} {sym : SymbolId}
  {w t u z y d : World S} {i j b : ObjectId} {k : Part} {v : V}
  {more : List V} {a : Trial} {opt : Option Text} {p : TemporalInfinity.Program}
  {sign : Sign} {strict monitor : Bool}

open TemporalWorld (checkAt checkAt_iff)
open TemporalTypes (Seen readValue lookup parts)
variable {fields : List Part}

theorem complete (k : Part) : k ∈ parts := by cases k <;> decide

def checkFields (j : ObjectId) (values : Bag) : List Part → Code S Unit
  | [] => .done ()
  | k::ks => seq (checkAt 2 j k.key (readValue (TemporalTypes.lookup k values))) (checkFields j values ks)

theorem fields_iff {values : Bag} : Runs sys (checkFields j values fields) w () t ↔
    (∀ k ∈ fields, Seen w j k (TemporalTypes.lookup k values)) ∧ w = t := by
  induction fields with
  | nil =>
    constructor
    · intro ran; cases ran; exact ⟨(fun _ h => by cases h),rfl⟩
    · rintro ⟨_,rfl⟩; exact .done
  | cons k ks ih =>
    rw [checkFields,seq_iff]
    constructor
    · rintro ⟨_,got,next⟩
      obtain ⟨first,rfl⟩ := checkAt_iff.mp got
      obtain ⟨more,eq⟩ := ih.mp next
      refine ⟨?_,eq⟩
      intro x member
      cases member with
      | head => exact first
      | tail _ hit => exact more _ hit
    · rintro ⟨all,rfl⟩
      exact ⟨_,checkAt_iff.mpr ⟨all k (.head _),rfl⟩,
        ih.mpr ⟨fun _ h => all _ (.tail _ h),rfl⟩⟩

def spread (p : TemporalInfinity.Program) (j : ObjectId) : Code S Unit :=
  if p.spread then checkFields j p.values parts else .done ()

theorem spread_iff : Runs sys (spread p j) w () t ↔
    (p.spread = true → ∀ k, Seen w j k (TemporalTypes.lookup k p.values)) ∧ w = t := by
  rw [spread]
  by_cases enable : p.spread = true
  · rw [ite_eq_left enable,fields_iff]
    exact and_congr_left' ⟨fun h _ k => h k (complete k),fun h k _ => h enable k⟩
  · rw [ite_eq_right enable]
    constructor
    · intro ran; cases ran; exact ⟨fun h => False.elim (enable h),rfl⟩
    · rintro ⟨_,rfl⟩; exact .done

end JsProof.Test262.TemporalInfinityComposition
