import Test262TemporalZoneBagSource

/-!
The comparison follows the caller's argument order. Equality needs
both the instant and time zone. Both calendars default to ISO.
An assertion on blank performs an inherited read on the returned Duration.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBag
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound)
open TemporalTransfer (Endpoints Output record)

variable {S : Type} {w u t : World S} {r : Realm} {s : Bool} {k : Kind}
  {x : Text} {z : Zone} {d : Civil} {i j : ObjectId} {a : Item} {b : Option Point}

def resultBlank (w : World S) (i : ObjectId) : Option V := do
  let .duration d ← w.internal i | none
  return .primitive (.flag (blank d))

def Blank (w : World S) (i : ObjectId) :=
  (∀ call : Calls S, call 10 (.object i) [] w.heap =
    (.normal (.primitive (.flag true)),w.heap) →
    Get call w.heap i (key "blank") (.object i) 2 (.normal (.primitive (.flag true)),w.heap)) ∧
  enter w.slots (.require .duration) (.object i) [] w.heap
    (fun j _ heap => (resultBlank w j).map (fun v => (.normal v,heap))) =
      some (.normal (.primitive (.flag true)),w.heap)

theorem readBlank {dur : Duration} (h : State r k t)
    (made : w.Created r.prototype (.duration dur) i t) (ok : blank dur = true) : Blank t i := by
  obtain ⟨_,_,node,slot,brand,_⟩ := made
  constructor
  · intro call dispatch
    obtain ⟨_,parent,own⟩ := h.blank
    refine ⟨_,Search.parent node rfl rfl (.own parent own),?_⟩
    rw [← dispatch]
    exact Objects.Read.getter
  · change t.slots i .duration = true at brand
    rw [Objects.Temporal.accepted brand]
    have v : resultBlank t i = some (.primitive (.flag true)) := by
      simp [resultBlank,slot,ok]
    change Option.map _ (resultBlank t i) = _
    rw [v]; rfl

inductive Measured (r : Realm) (k : Kind) (p : Point) (n : Int)
    (w t : World S) : Goal → Prop where
  | plain {dur : Duration} {i : ObjectId} :
      Exact.Result (decide (k = .since)) .hour (.zonedUTC p.n) (.zonedUTC n) dur →
      w.Created r.prototype (.duration dur) i t → Measured r k p n w t .completes
  | checked {dur : Duration} {i : ObjectId} :
      Exact.Result (decide (k = .since)) .hour (.zonedUTC p.n) (.zonedUTC n) dur →
      w.Created r.prototype (.duration dur) i t → blank dur = true → Blank t i →
      Measured r k p n w t .blank

theorem measure {p : Point} {n : Int} {dur : Duration} {g : Goal}
    (h : State r k w) (v : difference k p n = some dur)
    (goal : g = .completes ∨ (g = .blank ∧ blank dur = true)) :
    ∃ t, Measured r k p n w t g ∧ w.extendsHeap t := by
  have exactResult := Exact.computed v
  obtain ⟨j,t,_,c⟩ := World.created w r.prototype (v := .duration dur) exactResult.valid
  have ext := c.2.2.2.2.2.2
  rcases goal with rfl | ⟨rfl,yes⟩
  · exact ⟨t,.plain exactResult c,ext⟩
  · exact ⟨t,.checked exactResult c yes (readBlank (h.later ext) c yes),ext⟩

inductive Returned (j : ObjectId) (s : Bool) (rev : Bool) (x : Text) (z : Zone) (n : Int)
    (r : Realm) (w t : World S) : Kind → Option Point → Goal → Prop where
  | label {expected : Expected} {name : String} :
      Bound s name (.object j) → ZoneString.label z = expected.value x → w = t →
      Returned j s rev x z n r w t .create none (.label name expected)
  | zero {p : Point} {name : String} : Bound s name (.primitive (.number (.ofInt (compared rev p n)))) →
      compared rev p n = 0 → w = t →
      Returned j s rev x z n r w t .compare (some p) (.zero name)
  | compared {p : Point} : Int.natAbs (compared rev p n) ≤ 1 → w = t →
      Returned j s rev x z n r w t .compare (some p) .completes
  | equal {p : Point} : p.n = n → p.zone = z → w = t →
      Returned j s rev x z n r w t .equal (some p) .equal
  | distance {p : Point} {k : Kind} {g : Goal} : (k = .since ∨ k = .until) →
      Measured r k p n w t g → Returned j s rev x z n r w t k (some p) g

theorem range (rev : Bool) (p : Point) (n : Int) : Int.natAbs (compared rev p n) ≤ 1 := by
  unfold compared cmp
  split <;> split <;> first | decide | split <;> decide

end JsProof.Test262.TemporalZoneBag
