import Test262ArgumentOwnAttributesNames

/-! Snapshots are scoped to one contiguous group of field reads. A missing descriptor is a normal undefined result. Accessor identity is inspected on the snapshot, never by invoking the getter on the arguments object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentOwnAttributes
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)

open ArgumentScripts (Frame)

inductive Snapshot where
  | absent
  | record (id : ObjectId) (heap : Store)

def observe (m : Frame) (s : Text) : Option Snapshot := do
  let h := store m
  let o ← h.node m.id
  match o.own (.string s) with
  | none => return .absent
  | some _ =>
    let (j,t) ← FunctionStorage.capture h m.id (.string s)
    return .record j t

inductive Observed (m : Frame) (s : Text) : Snapshot → Prop
  | missing {o} : (store m).node m.id = some o → o.own (.string s) = none → Observed m s .absent
  | captured {j t} : FunctionStorage.Captured (store m) m.id (.string s) j t → Observed m s (.record j t)

theorem observed {m s v} (ok : observe m s = some v) : Observed m s v := by
  obtain ⟨o,node,tail⟩ := Assign.bind_some_iff.mp ok
  cases own : o.own (.string s) with
  | none =>
    rw [own] at tail
    cases tail
    exact .missing node own
  | some d =>
    rw [own] at tail
    obtain ⟨⟨j,t⟩,made,rest⟩ := Assign.bind_some_iff.mp tail
    cases rest
    exact .captured (FunctionStorage.captured made)

inductive Field where
  | value | writable | enumerable | configurable | getter | setter
  deriving Lean.ToExpr

def Field.keyOf : Field → Key
  | .value => key "value"
  | .writable => key "writable"
  | .enumerable => key "enumerable"
  | .configurable => key "configurable"
  | .getter => key "get"
  | .setter => key "set"

theorem accessor (f g : ObjectId) (e c : Bool) :
    let o := DescriptorScripts.attributes (.accessor (some f) (some g) e c)
    o.own Field.getter.keyOf = some (.fresh (.object f)) ∧
    o.own Field.setter.keyOf = some (.fresh (.object g)) ∧
    o.own Field.enumerable.keyOf = some (.fresh (flag e)) ∧
    o.own Field.configurable.keyOf = some (.fresh (flag c)) :=
  ⟨rfl,rfl,rfl,rfl⟩

def readField : Snapshot → Field → Option V
  | .record j h,k => FunctionSurface.read h j k.keyOf
  | .absent,_ => none

def Fetched (shot : Snapshot) (k : Field) (v : V) :=
  ∃ j h, shot = Snapshot.record j h ∧
    Get FunctionSurface.call h j k.keyOf (.object j) 4 (.normal v,h)

theorem fetched {shot k v} (ok : readField shot k = some v) : Fetched shot k v := by
  cases shot with
  | absent => cases ok
  | record j h => exact ⟨j,h,rfl,FunctionSurface.read_get ok⟩

end JsProof.Test262.ArgumentOwnAttributes
