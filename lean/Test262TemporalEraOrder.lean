import Test262TemporalEraSetup

/-!
A conversion that reaches the non-finite era year reads only this
prefix of the sorted field list. It cannot observe the month, the
time of day, an offset, a later field or an overflow getter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEra
open Objects Objects.Temporal
open TemporalConstruct (Input Literal)
open TemporalInvalid (Site Fixture)
open TemporalTypes (Part Bag)
open GeneratorMeta (ascii)
open Values (Text)

open TemporalInfinity (Fetch Read)
open GeneratorMeta (V)

def prefixFor (s : Site) : List Part :=
  if s.op = .toPlainDate then [.era,.eraYear]
  else if s.family = .yearMonth then [.calendar,.era,.eraYear]
  else [.calendar,.day,.era,.eraYear]

def throughYear : List Part → List Part
  | [] => []
  | k::ks => if k = .eraYear then [k] else k :: throughYear ks

theorem ordered (s : Site) :
    throughYear (TemporalInfinity.eraOrder s) = prefixFor s := by
  unfold TemporalInfinity.eraOrder prefixFor
  split
  · rfl
  · cases s.family <;> rfl

/-- Independent of the suffix. Every earlier field is actually
fetched and converted. The last read gets the overriding value. -/
inductive Reads (w : World S) (i : ObjectId) (xs : Bag) (v : V) :
    List Part → Prop where
  | last : Read w i .eraYear v → Reads w i xs v [.eraYear]
  | more {k ks} : k ≠ .eraYear →
      TemporalTypes.Seen w i k (TemporalTypes.lookup k xs) →
      TemporalTypes.Result k (TemporalTypes.lookup k xs) .proceed →
      Reads w i xs v ks → Reads w i xs v (k::ks)

theorem reads {w : World S} {i xs v ks} (trace : Fetch w i xs .eraYear v ks) :
    Reads w i xs v (throughYear ks) := by
  induction trace with
  | last get _ => exact .last get
  | next diff get converted _ ih =>
    rw [throughYear,ite_eq_right diff]
    exact .more diff get converted ih

theorem fields {w : World S} {i v} {p : Program}
    (trace : Fetch w i p.point.values .eraYear v p.point.order) :
    Reads w i p.point.values v (prefixFor p.site) := by
  rw [← ordered]
  exact reads trace

theorem namedValue {xs k id} (h : named xs k id = true) :
    TemporalTypes.lookup k xs = some (.text id) := by
  unfold named at h
  cases hit : TemporalTypes.lookup k xs with
  | none => rw [hit] at h; cases h
  | some atom =>
    rw [hit] at h
    cases atom with
    | text s =>
      have same : s = id := of_decide_eq_true h
      cases same
      rfl
    | _ => cases h

structure Verified (strict : Bool) (p : Program) : Prop where
  route : p.route = true
  bound : ∀ b, p.binding = some b → Gregorian b
  calendar : p.site.op ≠ .toPlainDate →
    TemporalTypes.lookup .calendar p.point.values = some (.text gregory)
  era : TemporalTypes.lookup .era p.point.values = some (.text (ascii "ad"))
  both : TemporalInfinity.Verified strict p.point
  order : ∀ (S : Type) (w : World S) (i : ObjectId) (v : V),
    Fetch w i p.point.values .eraYear v p.point.order →
    Reads w i p.point.values v (prefixFor p.site)

theorem verified {p : Program} (h : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨route,setup⟩,cal⟩,era⟩,program⟩ := h
  refine ⟨route,?_,?_,namedValue era,TemporalInfinity.verified program strict,fun _ _ _ _ => fields⟩
  · intro b hit
    rw [hit] at setup
    exact constructorOK setup
  · intro notDirect
    rw [ite_eq_right notDirect] at cal
    exact namedValue cal

end JsProof.Test262.TemporalEra
