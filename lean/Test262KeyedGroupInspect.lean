import Test262KeyedGroupMaterialize

/-!
Read-only result inspection. Object.keys uses OrdinaryOwnPropertyKeys and
the enumerable string filter. Map.keys observes each live entry in insertion
order. A group member check reads length and every dense array element.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedGroup
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Groups (Mode)
open ObjectBox (World)
open Keyed.Groups (Request Group Rows Origin End)


def enumerable (o : Object) (k : Key) : Option V := do
  let .string s := k | none
  let d ← o.own k
  guard d.enumerable
  return .primitive (.text s)

def keys (o : Output) : Mode → Option (List V)
  | .property => do
    let node ← o.env.heap.node o.id
    return node.ownKeys.filterMap (enumerable node)
  | .collection => do
    KeyedTable.verifyRead o.env.heap o.id (key "keys") (.object (KeyedIterator.method .map .keys))
    let ⟨.map,xs⟩ ← o.env.table o.id | none
    KeyedTable.verifyRead o.env.heap (KeyedIterator.iterProto .map) (key "next")
      (.object (KeyedIterator.nextId .map))
    return (Keyed.elements xs).map Keyed.Entry.key

def KeysRead (o : Output) (vs : List V) : Mode → Prop
  | .property => ∃ n, o.env.heap.node o.id = some n ∧
      vs = n.ownKeys.filterMap (enumerable n)
  | .collection =>
    ClassBoxed.Data o.env.heap o.id (key "keys") (.object (KeyedIterator.method .map .keys)) ∧
    ClassBoxed.Data o.env.heap (KeyedIterator.iterProto .map) (key "next")
      (.object (KeyedIterator.nextId .map)) ∧ ∃ xs es, o.env.table o.id = some ⟨.map,xs⟩ ∧
        Keyed.Visits xs (.openAt 0) es ∧ vs = es.map Keyed.Entry.key

def invokeMap (o : Output) (m : Keyed.Method) (args : List V) : Option V := do
  let t ← KeyedTable.select o.env o.id ⟨m,none,[]⟩
  let (.normal v,_) ← KeyedTable.invoke o.env t m args | none
  return v

def Invoked (o : Output) (v : V) (m : Keyed.Method) (args : List V) :=
  ∃ t z, KeyedTable.Selected o.env o.id ⟨m,none,[]⟩ t ∧
    KeyedTable.Invoked o.env t m args (.normal v) z

def members (o : Output) (k : V) : Mode → Option V
  | .property => do ObjectBox.read o.env.heap o.id (← keyOf k)
  | .collection => invokeMap o .get [k]

def MembersRead (o : Output) (k v : V) : Mode → Prop
  | .property => ∃ q, keyOf k = some q ∧ ClassBoxed.Data o.env.heap o.id q v
  | .collection => Invoked o v .get [k]

def compare (o : Output) (m : Mode) (k : V) (vs : List V) : Option Unit := do
  let .object a ← members o k m | none
  KeyedTable.verifyRead o.env.heap a Assign.lengthKey (num vs.length)
  let values ← KeyedTable.stream o.env.heap a 0 vs.length
  guard (decide (values = vs))

def Compared (o : Output) (m : Mode) (k : V) (vs : List V) :=
  ∃ a, MembersRead o k (.object a) m ∧
    ClassBoxed.Data o.env.heap a Assign.lengthKey (num vs.length) ∧
    KeyedTable.Reads o.env.heap a 0 vs.length vs

variable {o : Output} {vs : List V} {m : Mode} {k v : V}

theorem keys_sound (ok : keys o m = some vs) : KeysRead o vs m := by
  cases m with
  | property =>
    obtain ⟨_,n,done⟩ := unpack ok
    cases done;exact ⟨_,n,rfl⟩
  | collection =>
    obtain ⟨⟨⟩,read,more⟩ := unpack ok
    obtain ⟨⟨b,xs⟩,found,more⟩ := unpack more
    cases b <;> try cases more
    obtain ⟨⟨⟩,step,done⟩ := unpack more
    cases done
    exact ⟨KeyedTable.verify_iff.mp read,KeyedTable.verify_iff.mp step,
      _,_,found,Keyed.visits_all xs,rfl⟩

theorem invokeMap_sound {q : Keyed.Method} {args : List V}
    (ok : invokeMap o q args = some v) : Invoked o v q args := by
  obtain ⟨_,target,more⟩ := unpack ok
  obtain ⟨⟨r,_⟩,performed,done⟩ := unpack more
  cases r <;> cases done
  exact ⟨_,_,KeyedTable.select_iff.mp target,KeyedTable.invoke_iff.mp performed⟩

theorem members_sound (ok : members o k m = some v) : MembersRead o k v m := by
  cases m with
  | property =>
    obtain ⟨_,q,read⟩ := unpack ok
    exact ⟨_,q,ClassBoxed.data_iff.mp read⟩
  | collection => exact invokeMap_sound ok

theorem compare_sound (ok : compare o m k vs = some ()) : Compared o m k vs := by
  obtain ⟨a,read,more⟩ := unpack ok
  cases a <;> try cases more
  obtain ⟨⟨⟩,size,more⟩ := unpack more
  obtain ⟨_,seq,eq⟩ := unpack more
  cases of_decide_eq_true (guarded eq)
  exact ⟨_,members_sound read,KeyedTable.verify_iff.mp size,KeyedTable.stream_iff.mp seq⟩
end JsProof.Test262.KeyedGroup
