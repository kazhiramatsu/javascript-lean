import Test262DateHintRealm
import ObjectDateJSON

/-!
A single realm for Date.prototype.toJSON, the well-known hook and
ordinary Object.prototype fallback. Prefix nodes 0 through 19 are
reserved. Scripts supply all subsequent identities.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateJSONRealm
open Objects Objects.Dates
open GeneratorMeta (key)
open DateHintRealm (symbol owner symbols fn)
open IntrinsicOwn (Reads HasSlot)

def realm := {DateHintRealm.realm with
  calls := fun i => DateHintRealm.realm.calls i || (11 ≤ i && i < 20)}

def put (o : Object) (k : String) (i : ObjectId) :=
  o.put (key k) (.data (.object i) true false true)

def objectProto := put (put {} "valueOf" 15) "toString" 16
def proto := (put (put (put (put (DateRealm.Example.box "getTime" 2)
    "toISOString" 17) "valueOf" 18) "toString" 19) "toJSON" 11).put
    (.symbol symbol) (.data (.object 9) false false true)

def world (extra : S) (tail : List Object) : World S :=
  ⟨⟨[owner,proto,fn,DateRealm.Example.box "call" 4,fn,
    DateRealm.Example.box "constructor" 6,fn,objectProto,DateRealm.Example.box "forEach" 14,
    fn,symbols,fn,put fn "defineProperty" 13,fn,fn,fn,fn,fn,fn,fn] ++ tail,extra⟩,
    fun _ => none⟩

inductive Method where
  | hint
  | json
  deriving Lean.ToExpr

def Method.key : Method → Key
  | .hint => .symbol symbol
  | .json => GeneratorMeta.key "toJSON"

def Method.id : Method → ObjectId
  | .hint => 9
  | .json => 11

def Method.reads (m : Method) (h : Heap S) : Prop :=
  Reads h realm.ctor (GeneratorMeta.key "prototype") (.object 1) ∧
  (m = .hint → Reads h 10 (GeneratorMeta.key "toPrimitive") (.symbol symbol)) ∧
  Reads h 1 m.key (.object m.id) ∧ realm.calls m.id = true

structure Ready (w : World S) : Prop where
  base : DateRealm.Live realm .getTime w
  member : HasSlot w.heap 1 (key "toJSON") (.data (.object 11) true false true)
  named : HasSlot w.heap 10 (GeneratorMeta.key "toPrimitive") (.data (.symbol symbol) false false false)
  hook : HasSlot w.heap 1 (.symbol symbol) (.data (.object 9) false false true)
  json : w.heap.node 11 = some fn

theorem ready (extra : S) (tail : List Object) : Ready (world extra tail) :=
  ⟨⟨⟨owner,rfl,Object.own_put _ _ _⟩,⟨proto,rfl,rfl⟩,
      ⟨fn,rfl,rfl,rfl⟩,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl,rfl,rfl,
      ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,
    ⟨proto,rfl,rfl⟩,⟨symbols,rfl,Object.own_put _ _ _⟩,⟨proto,rfl,Object.own_put _ _ _⟩,rfl⟩

variable {S : Type} {w t : World S}

theorem Ready.keep (a : Ready w) (ext : w.extendsHeap t) : Ready t :=
  ⟨a.base.preserved ext,DateRealm.keeps ext a.member,DateRealm.keeps ext a.named,
    DateRealm.keeps ext a.hook,(ext.2 _ _ a.json).1⟩

theorem Ready.reads (a : Ready w) (m : Method) : m.reads w.heap := by
  refine ⟨HasSlot.read a.base.ctor,fun _ => HasSlot.read a.named,?_,?_⟩
  · cases m with
    | hint => exact HasSlot.read a.hook
    | json => exact HasSlot.read a.member
  · cases m <;> rfl

def Invocable (h : Heap S) :=
  realm.calls 4 = true ∧ ∀ call, Get call h 11 (key "call") (.object 11) 2
    (.normal (.object 4),h)

theorem Ready.invocable (a : Ready w) : Invocable w.heap := by
  obtain ⟨_,node,own⟩ := a.base.inherited
  exact ⟨rfl,fun _ => ⟨_,Search.parent a.json rfl rfl (.own node own),.data⟩⟩

end JsProof.Test262.DateJSONRealm
