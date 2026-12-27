import Test262ObjectLiteralRealm
import Test262DescriptorVerify

/-!
Descriptor objects are independent snapshots. Ordinary reads preserve
the receiver, and successful writes use the ordinary [[Set]] rules.
Only explicitly represented inherited properties can be observed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLiteral
open Values Objects

def receiver (h : Store) (x : String) : Option ObjectId := do
  let .object i ← lookup h x | none
  guard (h.extra.literals.contains i || h.extra.descriptors.contains i)
  return i

def readable (h : Store) (i : ObjectId) (k : Text) : Bool :=
  (h.node i).any fun o =>
    (o.own (.string k)).isSome ||
    (o.prototype == some root && (k == unitCodes "toString" || k == unitCodes "hasOwnProperty" ||
      h.extra.descriptors.contains i && ["get","set","value","writable"].any (unitCodes · == k)))

def readAt (h : Store) (i : ObjectId) (k : Text) : Option (V × Store) := do
  guard (readable h i k)
  let (.normal v,t) ← Objects.get invoke h i (.string k) (.object i) h.nodes.length | none
  return (v,t)

theorem readAt_sound {h i k v t} (ok : readAt h i k = some (v,t)) :
    readable h i k = true ∧
    Objects.Get invoke h i (.string k) (.object i) h.nodes.length (.normal v,t) := by
  rw [readAt] at ok
  obtain ⟨_,known,ok⟩ := Defaults.splitBind ok
  obtain ⟨pair,step,ok⟩ := Defaults.splitBind ok
  split at ok
  · cases ok; exact ⟨allowed known,Objects.get_iff.mpr step⟩
  · cases ok

def writeAt (h : Store) (x : String) (k : Text) (v : Datum) : Option Store := do
  let i ← receiver h x
  let o ← h.node i
  guard ((o.own (.string k)).isSome)
  let (.normal true,t) ←
    Objects.set invoke h i (.string k) (.primitive v) (.object i) h.nodes.length | none
  return t

def Written (h : Store) (x : String) (k : Text) (v : Datum) (t : Store) : Prop :=
  ∃ i, receiver h x = some i ∧
    Objects.Set invoke h i (.string k) (.primitive v) (.object i) h.nodes.length (.normal true,t)

theorem writeAt_sound {h x k v t} (ok : writeAt h x k v = some t) : Written h x k v t := by
  rw [writeAt] at ok
  obtain ⟨i,node,ok⟩ := Defaults.splitBind ok
  obtain ⟨_,_,ok⟩ := Defaults.splitBind ok
  obtain ⟨_,_,ok⟩ := Defaults.splitBind ok
  obtain ⟨pair,step,ok⟩ := Defaults.splitBind ok
  split at ok
  · cases ok; exact ⟨i,node,Objects.set_iff.mpr step⟩
  · cases ok

def snapshot (h : Store) (x : String) (k : Text) : Option (V × Store) := do
  let i ← receiver h x
  let o ← h.node i
  match o.own (.string k) with
  | none => return (.undef,h)
  | some d =>
    let (j,t) := h.allocate (DescriptorScripts.attributes d)
    return (.object j,{t with extra.descriptors := j :: h.extra.descriptors})

def Snapshot (h : Store) (x : String) (k : Text) (v : V) (t : Store) : Prop :=
  ∃ i o, receiver h x = some i ∧ h.node i = some o ∧ match o.own (.string k) with
  | none => v = .undef ∧ t = h
  | some d => ∃ j, v = .object j ∧ h.node j = none ∧
      t.node j = some (DescriptorScripts.attributes d) ∧
      ∀ r obj, h.node r = some obj → t.node r = some obj

theorem snapshot_sound {h x k v t} (ok : snapshot h x k = some (v,t)) : Snapshot h x k v t := by
  rw [snapshot] at ok
  obtain ⟨i,found,ok⟩ := Defaults.splitBind ok
  obtain ⟨o,node,ok⟩ := Defaults.splitBind ok
  refine ⟨i,o,found,node,?_⟩
  cases own : o.own (.string k) with
  | none =>
    rw [own] at ok
    cases ok; exact ⟨rfl,rfl⟩
  | some d =>
    rw [own] at ok
    cases ok
    exact ⟨_,rfl,h.allocate_fresh (DescriptorScripts.attributes d),h.node_allocate (DescriptorScripts.attributes d),
      fun _ _ hit => Heap.allocate_preserves hit (DescriptorScripts.attributes d)⟩

def Expected.fields : Expected → Object
  | .data v => DescriptorScripts.attributes (.fresh (.primitive v))
  | .accessor =>
    (ordinary.put (key "enumerable") (.fresh (.primitive (.flag true)))).put
      (key "configurable") (.fresh (.primitive (.flag true)))

def Expected.matchesKind : Expected → Descriptor → Bool
  | .data _,.data .. | .accessor,.accessor .. => true
  | _,_ => false

def project (h : Store) : DescriptorScripts.Store := ⟨h.nodes,{}⟩

def verifyAt (helper : Bool) (h : Store) (x : String) (k : Text) (e : Expected) : Option Store := do
  guard helper
  let i ← receiver h x
  let o ← h.node i
  guard (o.prototype == some root)
  let d ← o.own (.string k)
  guard (e.matchesKind d)
  let t ← DescriptorScripts.verifyPresent (project h) i (.string k) d e.fields false
  let n ← t.node i
  guard (n.own (.string k) = none)
  return ⟨t.nodes,h.extra⟩

def Verified (helper : Bool) (h : Store) (x : String) (k : Text) (e : Expected) (t : Store) : Prop :=
  helper = true ∧ ∃ i o d a n, receiver h x = some i ∧ h.node i = some o ∧
    o.own (.string k) = some d ∧ e.matchesKind d = true ∧
    DescriptorScripts.verifyPresent (project h) i (.string k) d e.fields false = some a ∧
    t = ⟨a.nodes,h.extra⟩ ∧ t.node i = some n ∧ n.own (.string k) = none

theorem verifyAt_sound {helper h x k e t} (ok : verifyAt helper h x k e = some t) :
    Verified helper h x k e t := by
  rw [verifyAt] at ok
  obtain ⟨_,present,ok⟩ := Defaults.splitBind ok
  obtain ⟨i,found,ok⟩ := Defaults.splitBind ok
  obtain ⟨o,node,ok⟩ := Defaults.splitBind ok
  obtain ⟨_,_,ok⟩ := Defaults.splitBind ok
  obtain ⟨d,own,ok⟩ := Defaults.splitBind ok
  obtain ⟨_,kind,ok⟩ := Defaults.splitBind ok
  obtain ⟨a,checked,ok⟩ := Defaults.splitBind ok
  obtain ⟨n,after,ok⟩ := Defaults.splitBind ok
  obtain ⟨_,absent,ok⟩ := Defaults.splitBind ok
  cases ok
  exact ⟨allowed present,i,o,d,a,n,found,node,own,allowed kind,checked,rfl,after,allowed absent⟩
end JsProof.Test262.ObjectLiteral
