import Test262IntlTagRead
import Test262IntlConstructionFacts
import ObjectIntlTag

/-!
Each command resolves through the current realm. Replacing or deleting a tag cannot justify a later assertion through a cached prototype. Both the explicit .call path and the direct inherited method path must still resolve.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl (Service)
open IntlConstruction (initial bound selected Selected root proto ctor read access reads
  calls objectProto objectCtor symbolCtor toStringId callId global tagKey proper Proper instanceOf)

def Holder.family : Holder → Service
  | .namespaceObject => .collator
  | .prototype s => s

def Holder.id : Holder → ObjectId
  | .namespaceObject => root
  | .prototype _ => proto

def Holder.initial (x : Holder) := IntlConstruction.initial x.family

def keyVisible (h : Store) : Bool :=
  read h global (key "Symbol") (.object symbolCtor) &&
    read h symbolCtor (key "toStringTag") (.symbol 0)

def method (h : Store) : Bool :=
  read h global (key "Object") (.object objectCtor) &&
  read h objectCtor (key "prototype") (.object objectProto) &&
  read h objectProto (key "toString") (.object toStringId) &&
  read h toStringId (key "call") (.object callId)

structure Method (h : Store) : Prop where
  object : access h global (key "Object") (.object objectCtor)
  path : access h objectCtor (key "prototype") (.object objectProto)
  target : access h objectProto (key "toString") (.object toStringId)
  forwarding : access h toStringId (key "call") (.object callId)

theorem resolved {h} (ok : method h = true) : Method h := by
  rw [method,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨reads ok.1.1.1,reads ok.1.1.2,reads ok.1.2,reads ok.2⟩

def operand (x : Holder) (h : Store) : Receiver → Option (ObjectId × Store)
  | .direct => do
    guard (decide (x = .namespaceObject))
    guard (read h root (key "toString") (.object toStringId))
    return (root,h)
  | .original => do guard (method h); return (x.id,h)
  | .fresh arg => do
    guard (method h)
    let .prototype s := x | none
    instanceOf s arg h

inductive ReceiverAt (h : Store) : Holder → Receiver → ObjectId → Store → Prop where
  | direct : access h root (key "toString") (.object toStringId) →
      ReceiverAt h .namespaceObject .direct root h
  | original : Method h → ReceiverAt h x .original x.id h
  | created : Method h → Proper s r h i t → ReceiverAt h (.prototype s) (.fresh r) i t

theorem receiver_at {h} {x : Holder} {q i t} (live : Selected x.family h)
    (ok : operand x h q = some (i,t)) : ReceiverAt h x q i t := by
  cases q with
  | direct =>
    obtain ⟨_,only,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    have target := of_decide_eq_true (guarded only)
    cases ok
    cases target
    exact .direct (reads (guarded read))
  | original =>
    obtain ⟨_,seen,ok⟩ := unpack ok
    cases ok
    exact .original (resolved (guarded seen))
  | fresh arg =>
    obtain ⟨_,seen,ok⟩ := unpack ok
    cases x with
    | namespaceObject => cases ok
    | prototype s => exact .created (resolved (guarded seen)) (proper live ok)

def realm : Boxing.Realm Unit := ⟨objectProto,fun _ => none,fun _ _ _ => ()⟩

def render (x : Holder) (h : Store) (q : Receiver) (v : Text) : Option Store := do
  let (i,t) ← operand x h q
  guard (decide (Tagging.run (Intl.Label.ops realm calls) t (.object i) =
    some (.normal (.primitive (.text v)),t)))
  return t

def Shown (x : Holder) (h : Store) (q : Receiver) (v : Text) (t : Store) : Prop :=
  ∃ i, ReceiverAt h x q i t ∧ Tagging.Describes (Intl.Label.ops realm calls) t
    (.object i) (.normal (.primitive (.text v)),t)

theorem shown {x : Holder} {h q v t} (live : Selected x.family h)
    (ok : render x h q v = some t) : Shown x h q v t := by
  obtain ⟨⟨i,u⟩,source,ok⟩ := unpack ok
  obtain ⟨_,matchTag,ok⟩ := unpack ok
  cases ok
  exact ⟨i,receiver_at live source,Tagging.sound (of_decide_eq_true (guarded matchTag))⟩

end JsProof.Test262.IntlTag
