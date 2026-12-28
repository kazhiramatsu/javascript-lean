import Test262DateHook

/-!
The relevant projection of new Test262Error() allocates a fresh
unbranded object, supplies the empty message and inherits constructor.
The assert.throws comparison uses the constructor reached by Get.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateFailure
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateTable (Table)
open IntrinsicOwn (HasSlot Reads)
open TemporalBuiltin (ValueSlot)

structure Harness where
  ctor : ObjectId
  proto : ObjectId

structure Available (h : Harness) (w : World Nat) : Prop where
  ctor : HasSlot w.heap h.ctor (key "prototype") (.data (.object h.proto) true false false)
  proto : ValueSlot w.heap h.proto "constructor" h.ctor

variable {h : Harness} {w t : World Nat}

theorem Available.keep (start : Available h w) (ext : w.extendsHeap t) : Available h t :=
  ⟨DateRealm.keeps ext start.ctor,DateRealm.keeps ext start.proto⟩

theorem prepare (r : Table) (w : World Nat) :
    ∃ h t, Available h t ∧ w.extendsHeap t := by
  let n := w.heap.nodes.length
  let c := ({prototype := some r.realm.functionProto} : Object).put
    (key "prototype") (.data (.object (n+1)) true false false)
  let p := ({prototype := some r.realm.objectProto} : Object).put
    (key "constructor") (.data (.object n) true false true)
  let u := w.push c none
  obtain ⟨_,node,_,a⟩ := World.pushed w c none
  obtain ⟨_,proto,_,b⟩ := World.pushed u p none
  have next : u.heap.nodes.length = n+1 := by
    change (w.heap.nodes ++ [c]).length = _
    rw [List.length_append]
    rfl
  rw [next] at proto
  exact ⟨⟨n,n+1⟩,_,⟨⟨c,(b.2 _ _ node).1,Object.own_put _ _ _⟩,
    ⟨p,proto,Object.own_put _ _ _⟩⟩,World.append a b⟩

def error (h : Harness) : Object :=
  ({prototype := some h.proto} : Object).put (key "message") (.fresh (str ""))

def raised (h : Harness) (w : World Nat) := w.push (error h) none

def exception (w : World Nat) : V := .object w.heap.nodes.length

def Caught (h : Harness) (w t : World Nat) (v : V) : Prop :=
  ∃ id, v = .object id ∧ w.heap.node id = none ∧ t.heap.node id = some (error h) ∧
    t.internal id = none ∧ Reads w.heap h.ctor (key "prototype") (.object h.proto) ∧
    Reads t.heap id (key "message") (str "") ∧ ∀ call,
      Get call t.heap id (key "constructor") (.object id) 2 (.normal (.object h.ctor),t.heap)

theorem caught (live : Available h w) :
    Caught h w (raised h w) (exception w) ∧ w.extendsHeap (raised h w) := by
  obtain ⟨fresh,node,slot,pres⟩ := World.pushed w (error h) none
  obtain ⟨_,base,own⟩ := (live.keep pres).proto
  refine ⟨⟨_,rfl,fresh,node,slot,HasSlot.read live.ctor,?_,?_⟩,pres⟩
  · exact HasSlot.read (w := true) (e := true) (c := true) ⟨_,node,Object.own_put _ _ _⟩
  · exact fun _ => ⟨_,Search.parent node rfl rfl (.own base own),.data⟩

end JsProof.Test262.DateFailure
