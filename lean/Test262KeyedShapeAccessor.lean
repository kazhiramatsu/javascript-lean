import Test262KeyedShapeHelper

/-!
Calling the detached species getter depends only on the receiver.
The size getter has no such rule. Descriptor checks operate directly
on the materialized object and follow every requested helper probe.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Initial)
open GeneratorMeta (Probe)
open ObjectBox (World)

def metadata (s : Site) (property : Text) (q : Probe) : Option Unit := do
  let p ← inspect realm s
  verify p.heap s.fn (.string property) q

def Metadata (s : Site) (property : Text) (q : Probe) :=
  ∃ p, DescriptorOf realm s p ∧ Verified p.heap s.fn (.string property) q

def named (s : Site) (d : Datum) : Option Unit := do
  let p ← inspect realm s
  KeyedTable.verifyRead p.heap s.fn (key "name") (.primitive d)

def Named (s : Site) (d : Datum) :=
  ∃ p, DescriptorOf realm s p ∧ ClassBoxed.Data p.heap s.fn (key "name") (.primitive d)

def returnThis (s : Site) : Option Unit := do
  guard (decide (s.slot = .species))
  let (i,t) := realm.allocate KeyedTable.object
  let p ← inspect t s
  KeyedTable.verifyRead p.heap s.fn (key "call") (.object KeyedTable.callId)
  let (.normal value,_) := speciesCall s.fn (.object i) [] p.heap | none
  guard (decide (value = .object i))

def Returns (s : Site) :=
  s.slot = .species ∧ ∃ i t p, realm.allocate KeyedTable.object = (i,t) ∧
    DescriptorOf t s p ∧ ClassBoxed.Data p.heap s.fn (key "call") (.object KeyedTable.callId) ∧
    ∀ receiver, speciesCall s.fn receiver [] p.heap = (.normal receiver,p.heap)

def typeof (s : Site) (v : V) : Option V := do
  if v = .undef then return str "undefined"
  guard (decide (v = .object s.fn))
  return str "function"

def actual (p : Pair) (s : Site) : Attribute → Option V
  | .rawSet => ObjectBox.read p.heap p.id (key "set")
  | .typeSet => do typeof s (← ObjectBox.read p.heap p.id (key "set"))
  | .typeGet => do typeof s (← ObjectBox.read p.heap p.id (key "get"))

def claim (p : Pair) (s : Site) (a : Claim) : Option Unit := do
  let v ← actual p s a.part
  guard (decide (v = .primitive a.expected))

def trialStep (p : Pair) (s : Site) (writes : Bool) :=
  if writes then readonly p.heap s else some p.heap

def descriptor (s : Site) (a b : Claim) (writes : Bool) : Option Unit := do
  let p ← inspect realm s
  claim p s a
  claim p s b
  let h ← trialStep p s writes
  visibility h s

def Accessor (s : Site) (a b : Claim) (writes : Bool) :=
  ∃ p h, DescriptorOf realm s p ∧ actual p s a.part = some (.primitive a.expected) ∧
    actual p s b.part = some (.primitive b.expected) ∧
    (if writes then Readonly p.heap s h else h = p.heap) ∧ VisibleChecks h s

def aliasOf (b : Brand) (m : String) (q : Probe) : Option Unit := do
  guard (!b.weak)
  let id := KeyedTable.proto b
  let v ← ObjectBox.read realm id iterator
  KeyedTable.verifyRead realm id (key m) v
  verify realm id iterator q

def Aliased (b : Brand) (m : String) (q : Probe) :=
  let id := KeyedTable.proto b
  let v := Value.object (KeyedIterator.method b (KeyedIterator.defaultView b))
  b.weak = false ∧ ClassBoxed.Data realm id iterator v ∧
    ClassBoxed.Data realm id (key m) v ∧ Verified realm id iterator q

variable {s : Site} {property : Text} {q : Probe} {d : Datum} {p : Pair}
  {x y : Claim} {writes : Bool} {b : Brand} {m : String}

theorem metadata_sound (ok : metadata s property q = some ()) : Metadata s property q := by
  obtain ⟨_,made,ran⟩ := unpack ok
  exact ⟨_,descriptorOf made,verified ran⟩

theorem named_sound (ok : named s d = some ()) : Named s d := by
  obtain ⟨_,made,ran⟩ := unpack ok
  exact ⟨_,descriptorOf made,KeyedTable.verify_iff.mp ran⟩

theorem returns (ok : returnThis s = some ()) : Returns s := by
  obtain ⟨_,kind,rest⟩ := unpack ok
  obtain ⟨_,made,rest⟩ := unpack rest
  obtain ⟨⟨⟩,read,_⟩ := unpack rest
  have got := descriptorOf made
  have which := of_decide_eq_true (guarded kind)
  refine ⟨which,_,_,_,rfl,got,KeyedTable.verify_iff.mp read,?_⟩
  intro receiver
  rw [Site.fn,which]
  exact species_returns got.strong _ _

theorem claimed (ok : claim p s x = some ()) :
    actual p s x.part = some (.primitive x.expected) := by
  obtain ⟨_,found,eq⟩ := unpack ok
  exact found.trans (congrArg some (of_decide_eq_true (guarded eq)))

theorem accessor (ok : descriptor s x y writes = some ()) : Accessor s x y writes := by
  obtain ⟨_,desc,rest⟩ := unpack ok
  obtain ⟨⟨⟩,a,rest⟩ := unpack rest
  obtain ⟨⟨⟩,b,rest⟩ := unpack rest
  obtain ⟨_,step,ran⟩ := unpack rest
  refine ⟨_,_,descriptorOf desc,claimed a,claimed b,?_,visibleChecks ran⟩
  cases writes with
  | false => exact (Option.some.inj step).symm
  | true => exact checked step

theorem aliased (ok : aliasOf b m q = some ()) : Aliased b m q := by
  obtain ⟨_,valid,rest⟩ := unpack ok
  obtain ⟨_,found,rest⟩ := unpack rest
  obtain ⟨⟨⟩,equal,ran⟩ := unpack rest
  have strong := (Bool.not_eq_true' _).mp (guarded valid)
  cases Option.some.inj (found.symm.trans (alias strong))
  exact ⟨strong,ClassBoxed.data_iff.mp found,KeyedTable.verify_iff.mp equal,verified ran⟩
end JsProof.Test262.KeyedShape
