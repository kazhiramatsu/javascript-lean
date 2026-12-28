import Test262TemporalZoneRealm

/-!
The ISO parser is evaluated before reading the clock. The clock may
choose independently on each successful invocation. The fresh receiver
keeps its UTC coordinate alongside the fixed offset identifier.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZone
open Objects Objects.Temporal
open Objects.Temporal.ZoneString (Zone Verdict label stamp Clock)
open GeneratorMeta (V str flag key)
open Values (Text)
open TemporalInvalid (text)

variable {S : Type} {r : Realm} {e : Aux} {k : Now.Kind} {v : Zone}
  {w t : World S} {i : ObjectId} {x : Text} {a : Action}

-- The general Temporal World stores the UTC coordinate. This projection
-- also stores [[TimeZone]] and can start from an arbitrary prior table.
abbrev Zones := ObjectId → Option Zone

def store (zs : Zones) (i : ObjectId) (s : ISO.Bounds.Stamp) : Zones :=
  fun j => if i = j then
    match s.payload with
    | .zonedUTC _ => some s.zone
    | _ => none
  else zs j

theorem frame (zs : Zones) (s : ISO.Bounds.Stamp) {j} (old : i ≠ j) :
    store zs i s j = zs j := by rw [store,ite_eq_right old]

def run (clock : Clock) (r : Realm) (e : Aux) (k : Now.Kind) (x : Text) (w : World S)
    (zs : Zones) : Option ((Objects.Completion V × World S) × Zones) :=
  match h : ZoneString.parse x with
  | .none => none
  | .some (.invalid _) => some (TemporalInvalid.raiseRange e w,zs)
  | .some (.valid z) => do
    let sample := clock k z (ZoneString.accepted h) w.heap.nodes.length
    let (i,t) ← w.create r.proto (stamp k sample).payload
    return ((.normal (.object i),t),store zs i (stamp k sample))

theorem prior {fault} (bad : ZoneString.parse x = some (.invalid fault))
    (r : Realm) (e : Aux) (k : Now.Kind) (w : World S) (clock : Clock) (zs : Zones) :
    run clock r e k x w zs = some (TemporalInvalid.raiseRange e w,zs) := by
  unfold run
  split
  · rename_i h; rw [bad] at h; cases h
  · rfl
  · rename_i z h; rw [bad] at h; cases h

def Made (r : Realm) (k : Now.Kind) (y : ZoneString.Sample v k)
    (w : World S) (i : ObjectId) (t : World S) :=
  w.create r.proto (stamp k y).payload = some (i,t) ∧
  w.Created r.proto (stamp k y).payload i t

theorem success (ok : ZoneString.parse x = some (.valid v)) (clock : Clock)
    (r : Realm) (e : Aux) (k : Now.Kind) (w : World S) :
    let y := clock k v (ZoneString.accepted ok) w.heap.nodes.length
    ∃ i t, Made r k y w i t ∧ ∀ zs, run clock r e k x w zs =
      some ((.normal (.object i),t),store zs i (stamp k y)) := by
  intro y
  obtain ⟨i,t,created⟩ := World.created w r.proto (ZoneString.facts k y).2
  refine ⟨i,t,created,?_⟩
  intro zs
  unfold run
  split
  · rename_i h; rw [ok] at h; cases h
  · rename_i f h; rw [ok] at h; cases h
  · rename_i z h
    rw [ok] at h
    cases h
    dsimp only
    rw [created.1]
    rfl

def field (zs : Zones) (w : World S) (i : ObjectId) : Option V := do
  let some (.zonedUTC _) := w.internal i | none
  return text (label (← zs i))

def Accessed (r : Realm) (t : World S) (i : ObjectId) (z : Zone) (zs : Zones) :=
  (∀ call : Calls S, call (r.getter .zone) (.object i) [] t.heap =
    (.normal (text (label z)),t.heap) →
    Get call t.heap i (key "timeZoneId") (.object i) 2 (.normal (text (label z)),t.heap)) ∧
  enter t.slots (.require .zonedDateTime) (.object i) [] t.heap
    (fun j _ heap => (field zs t j).map (fun result => (.normal result,heap))) =
      some (.normal (text (label z)),t.heap)

theorem accessor (live : Live r e .zonedDateTime t)
    {y : ZoneString.Sample v .zonedDateTime}
    (ok : Made r .zonedDateTime y w i t) : ∀ zs, Accessed r t i v (store zs i (stamp .zonedDateTime y)) := by
  intro zs
  obtain ⟨_,_,node,slot,brand,_⟩ := ok.2
  constructor
  · intro call dispatch
    obtain ⟨_,parent,own⟩ := live.now.fields .zone (by decide)
    refine ⟨_,Search.parent node rfl rfl (.own parent own),?_⟩
    rw [← dispatch]
    exact Objects.Read.getter
  · change t.slots i .zonedDateTime = true at brand
    rw [accepted brand]
    have stored : store zs i (stamp .zonedDateTime y) i = some v := by
      rw [store,ite_eq_left rfl]
      rfl
    have value : field (store zs i (stamp .zonedDateTime y)) t i = some (text (label v)) := by
      rw [field,slot]
      rw [stored]
      rfl
    change Option.map _ (field _ t i) = _
    rw [value]
    rfl

end JsProof.Test262.TemporalZone
