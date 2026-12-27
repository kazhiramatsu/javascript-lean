import Test262KeyedRecordRoute

/-!
Check the callable identity, extensibility, prototype and @@toStringTag
of each observed function. Invoke the shared Object.prototype.toString
projection on the actual function object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRecord
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)

def tagOps : Tagging.Operations ObjectBox.State where
  realm := ObjectBox.realm
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots h i := {callable := callable h i}
  get h i k self := Objects.get plain.calls h i k self h.nodes.length

theorem ordered (h : World) (v : V) : Tagging.Ordered tagOps h v := by
  intro i t _ j o k handler _ _ proxy
  cases proxy

def inspect (s : State) (op : Operation) : Inspection → Option State
  | .aliasType expected => do
    aliasRead s op
    guard (callable s.heap (method op))
    guard (decide (expected = GeneratorMeta.ascii "function"))
    return s
  | .extensible expected => do
    locate s op
    let o ← s.heap.node (method op)
    guard (decide (o.extensible = expected))
    return s
  | .tag expected => do
    locate s op
    let (.normal v,t) ← Tagging.run tagOps s.heap (.object (method op)) | none
    guard (decide (v = .primitive (.text expected)))
    return s.update t
  | .parent => do
    locate s op
    let (.normal v,t) ← Lineage.objectGet ObjectBox.realm s.heap (.object (method op)) | none
    KeyedTable.verifyRead t ObjectBox.Brand.function.ctor (key "prototype") v
    return s.update t

def Inspected (s : State) (op : Operation) (z : State) : Inspection → Prop
  | .aliasType expected => ObjectBox.lookup s.heap op.method.label = some (.object (method op)) ∧
      callable s.heap (method op) = true ∧ expected = GeneratorMeta.ascii "function" ∧ z = s
  | .extensible expected => Located s op ∧ ∃ o, s.heap.node (method op) = some o ∧
      o.extensible = expected ∧ z = s
  | .tag expected => Located s op ∧ ∃ t, Tagging.Describes tagOps s.heap (.object (method op))
      (.normal (.primitive (.text expected)),t) ∧ z = s.update t
  | .parent => Located s op ∧ ∃ o, s.heap.node (method op) = some o ∧
      ClassBoxed.Data s.heap ObjectBox.Brand.function.ctor (key "prototype")
        (Prototypes.encode o.prototype) ∧ z = s

theorem inspect_iff {s z : State} {op : Operation} {k : Inspection} :
    inspect s op k = some z ↔ Inspected s op z k := by
  cases k with
  | aliasType expected =>
    constructor
    · intro ok
      obtain ⟨_,found,ok⟩ := unpack ok
      obtain ⟨_,fn,ok⟩ := unpack ok
      obtain ⟨_,eq,done⟩ := unpack ok
      cases done;exact ⟨alias_iff.mp found,guarded fn,of_decide_eq_true (guarded eq),rfl⟩
    · rintro ⟨found,fn,eq,rfl⟩
      exact repack (alias_iff.mpr found) (repack (x := ()) (by rw [fn];rfl)
        (repack (x := ()) (by rw [decide_eq_true eq];rfl) rfl))
  | extensible expected =>
    constructor
    · intro ok
      obtain ⟨_,found,ok⟩ := unpack ok
      obtain ⟨_,node,ok⟩ := unpack ok
      obtain ⟨_,eq,done⟩ := unpack ok
      cases done;exact ⟨locate_iff.mp found,_,node,of_decide_eq_true (guarded eq),rfl⟩
    · rintro ⟨found,_,node,eq,rfl⟩
      exact repack (locate_iff.mpr found) (repack node
        (repack (x := ()) (by rw [decide_eq_true eq];rfl) rfl))
  | tag expected =>
    constructor
    · intro ok
      obtain ⟨_,found,ok⟩ := unpack ok
      obtain ⟨⟨result,_⟩,tag,ok⟩ := unpack ok
      cases result <;> try contradiction
      obtain ⟨_,eq,done⟩ := unpack ok
      cases done
      cases of_decide_eq_true (guarded eq)
      exact ⟨locate_iff.mp found,_,Tagging.sound tag,rfl⟩
    · rintro ⟨found,_,tag,rfl⟩
      refine repack (locate_iff.mpr found) (repack (Tagging.complete (ordered _ _) tag) ?_)
      exact repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl
  | parent =>
    constructor
    · intro ok
      obtain ⟨_,found,ok⟩ := unpack ok
      obtain ⟨⟨result,_⟩,p,ok⟩ := unpack ok
      obtain ⟨_,node,eq⟩ := Lineage.direct_iff.mp p
      cases eq
      obtain ⟨_,read,done⟩ := unpack ok
      cases done
      exact ⟨locate_iff.mp found,_,node,KeyedTable.verify_iff.mp read,rfl⟩
    · rintro ⟨found,_,node,read,rfl⟩
      exact repack (locate_iff.mpr found)
        (repack (Lineage.direct_iff.mpr ⟨_,node,rfl⟩) (repack (KeyedTable.verify_iff.mpr read) rfl))
end JsProof.Test262.KeyedRecord
