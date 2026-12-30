import Test262SpeciesMetaRealm

/-! Check each data lookup before materialization. Reading the
descriptor copies the accessor pair without invoking the getter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.SpeciesMeta
open Objects
open Values (Text Datum)
open PrimitiveHome (key address)
open Symbols (Constant)
open IntrinsicOwn (Reads Fresh)

def sees (h : World) (id : ObjectId) (k : Key) (v : Objects.Value) : Bool :=
  match (h.node id).bind (fun o => o.own k) with
  | some (.data old ..) => decide (old = v)
  | _ => false

theorem seen {id : ObjectId} (ok : sees h id k v = true) : Reads h id k v := by
  unfold sees at ok
  split at ok
  next old w e c hit =>
    obtain ⟨o,node,own⟩ := Assign.bind_some_iff.mp hit
    cases of_decide_eq_true ok
    exact IntrinsicOwn.reads node own
  next => cases ok

def refers (h : World) (f : Family) := sees h root (key f.name) (.object f.id)

def knows (h : World) :=
  sees h root (key "Symbol") (.object symbol) &&
  sees h symbol (key "species") (.symbol Constant.species.id)

def Knows (h : World) :=
  Reads h root (key "Symbol") (.object symbol) ∧
  Reads h symbol (key "species") (.symbol Constant.species.id)

theorem known (ok : knows h = true) : Knows h := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨seen a,seen b⟩

def access (h : World) : Site → Bool
  | .species f => refers h f && knows h
  | .field _ => refers h .regexp &&
    sees h Family.regexp.id (key "prototype") (.object Family.regexp.proto)

def Access (h : World) : Site → Prop
  | .species f =>
    Reads h root (key f.name) (.object f.id) ∧ Knows h
  | .field _ => Reads h root (key Family.regexp.name) (.object Family.regexp.id) ∧
    Reads h Family.regexp.id (key "prototype") (.object Family.regexp.proto)

theorem accessed (ok : access h s = true) : Access h s := by
  cases s with
  | species f =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨seen a,known b⟩
  | field p =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨seen a,seen b⟩

def query (h : World) (s : Site) : Option (ObjectId × World) := do
  guard (sees h root (key "Object") (.object objectId) &&
    sees h objectId queryKey (.object queryId) && access h s)
  let o ← h.node s.owner
  guard (decide (o.own s.property = some s.desc))
  return h.allocate (IntrinsicOwn.materialize base s.desc)

structure Queried (h : World) (s : Site) (id : ObjectId) (t : World) : Prop where
  rootRead : Reads h root (key "Object") (.object objectId)
  method : Reads h objectId queryKey (.object queryId)
  target : Access h s
  own : ∃ o, h.node s.owner = some o ∧ o.own s.property = some s.desc
  evaluated : IntrinsicOwn.getOwnDescriptor h s.owner base s.property =
    some (.normal (.object id),t)
  fresh : Fresh h t base id s.desc

theorem queried {id : ObjectId} (ok : query h s = some (id,t)) : Queried h s id t := by
  obtain ⟨_,guarded,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded guarded)
  obtain ⟨rootRead,method⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp rest
  have own := of_decide_eq_true (GeneratorMeta.guarded hit)
  cases done
  refine ⟨seen rootRead,seen method,accessed b,⟨o,node,own⟩,?_,IntrinsicOwn.created _ _ _⟩
  rw [IntrinsicOwn.getOwnDescriptor,node]
  change some (IntrinsicOwn.fromDescriptor h base (o.own s.property)) = _
  rw [own]
  rfl

theorem Queried.getter (made : Queried h s j t) :
    Reads t j IntrinsicOwn.Part.getter.key (.object s.getter) :=
  made.fresh.read (f := .getter) rfl

end JsProof.Test262.SpeciesMeta
