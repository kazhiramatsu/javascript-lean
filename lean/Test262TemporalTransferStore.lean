import Test262TemporalTransferArguments

/-!
The zoned result has separate epoch and identifier slots. Its inherited
getter uses the new object, and earlier entries in the time-zone table
survive. The default formatting precision leaves the instant exact.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTransfer
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Transfer (Method classify epoch ready suffix six)
open Objects.Temporal.ZoneString (Zone Verdict label)
open ISO.Bounds (zoneNS)
open GeneratorMeta (V key ascii)
open TemporalZone (Expected Form Action Zones)
open TemporalInvalid (text)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalInvalid (Realm)

def Bound (strict : Bool) (x : String) (j : V) : Prop :=
  ∀ global, ∃ (before after : TopLevel.Env),
    (TopLevel.Env.mk global []).declare (.script strict) (key x) .constant = some before ∧
    before.read (.script strict) (key x) = none ∧
    before.initialize (key x) j = some after ∧
    after.read (.script strict) (key x) = some j ∧
    after.target = global ∧ ∀ v, after.assign (.script strict) (key x) v = none

theorem bound (strict : Bool) (x : String) (j : V) : Bound strict x j := by
  intro global
  let a := TopLevel.Env.mk global []
  let b := a.push (key x) TopLevel.Kind.constant.initial
  let c := b.push (key x) ⟨some j,false⟩
  refine ⟨b,c,rfl,?_,?_,?_,rfl,?_⟩
  · rw [TopLevel.read_head]; rfl
  · exact TopLevel.initialize_head _ _ _ _
  · rw [TopLevel.read_head]
  · exact TopLevel.immutable _ _ _ _

variable {S : Type} {w t u : World S} {r : Realm} {e : Endpoints} {m : Method}
  {s : Bool} {p : Program} {v : Option Payload} {i j : ObjectId} {x : Text}
variable {n : Int} {z : Zone}

def Output (e : Endpoints) (t : World S) (i : ObjectId) (z : Zone) (zs : Zones) :=
  (∀ call : Calls S, call e.getter (.object i) [] t.heap =
    (.normal (text (label z)),t.heap) →
    Get call t.heap i (key "timeZoneId") (.object i) 2 (.normal (text (label z)),t.heap)) ∧
  enter t.slots (.require .zonedDateTime) (.object i) [] t.heap
    (fun j _ heap => (TemporalZone.field zs t j).map (fun result => (.normal result,heap))) =
      some (.normal (text (label z)),t.heap)

def record (n : Int) (z : Zone) : ISO.Bounds.Stamp := ⟨.zonedUTC n,z,none⟩

theorem getter (live : Live r e m t) (made : w.Created r.prototype (.zonedUTC n) i t)
    (zs : Zones) : Output e t i z (TemporalZone.store zs i (record n z)) := by
  obtain ⟨_,_,node,slot,brand,_⟩ := made
  constructor
  · intro call dispatch
    obtain ⟨_,parent,own⟩ := live.getter
    refine ⟨_,Search.parent node rfl rfl (.own parent own),?_⟩
    rw [← dispatch]
    exact Objects.Read.getter
  · change t.slots i .zonedDateTime = true at brand
    rw [Objects.Temporal.accepted brand]
    have stored : TemporalZone.store zs i (record n z) i = some z := by
      rw [TemporalZone.store,ite_eq_left rfl]; rfl
    have value : TemporalZone.field (TemporalZone.store zs i (record n z)) t i =
        some (text (label z)) := by
      rw [TemporalZone.field,slot]
      rw [stored]
      rfl
    change Option.map _ (TemporalZone.field _ t i) = _
    rw [value]; rfl

theorem noRound (n : Int) : Rounding.instant .trunc n 1 = n := by
  simp [Rounding.instant,Rounding.rounded,Rounding.Rule.choose]

structure Zoned (s : Bool) (r : Realm) (e : Endpoints) (m : Method)
    (v : Option Payload) (z : Zone) (name : String) (expected : Text) (w t : World S) : Prop where
  result : ∃ n i, Transfer.Coordinate z m v n ∧
    w.create r.prototype (.zonedUTC n) = some (i,t) ∧ w.Created r.prototype (.zonedUTC n) i t ∧
    Bound s name (.object i) ∧ label z = expected ∧
    ∀ zs, Output e t i z (TemporalZone.store zs i (record n z)) ∧
      ∀ j, i ≠ j → TemporalZone.store zs i (record n z) j = zs j

structure Formatted (s : Bool) (r : Realm) (v : Option Payload) (z : Zone)
    (name : String) (expected : Text) (w t : World S) : Prop where
  result : ∃ n c i, v = some (.instant n) ∧ Rounding.instant .trunc n 1 = n ∧
    w.create r.prototype (.instant n) = some (i,t) ∧ w.Created r.prototype (.instant n) i t ∧
    Epoch.Local n (zoneNS z) c ∧
    Bound s name (text (Render.combined .auto c ++ suffix z)) ∧
    six (Render.combined .auto c ++ suffix z) = expected ∧ expected = suffix z

end JsProof.Test262.TemporalTransfer
