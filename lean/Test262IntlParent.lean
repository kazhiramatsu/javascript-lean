import Test262IntlBuiltin
import Test262IntlSurfaceData

/-! ECMA-402 §8.1, §8.2, and each service constructor's prototype.
    The global binding, Script this value and Object constructor path
    are resolved on the same unchanged heap as the two observations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.IntlParent
open Objects
open GeneratorMeta (V key ascii flag str)
open TemporalBuiltin (Parents Target Live)
open Constructors (Binds)

open TemporalBuiltin (ValueSlot PrototypeSlot)
open IntrinsicOwn (Reads HasSlot)
open ProtoRealm.Read (take word)

inductive Program where
  | root
  | prototype (owner : String)
  deriving Lean.ToExpr

abbrev Tokens := Runtime.Tokens
def lexAll := IntlBuiltin.lexAll

def parse (ts : Tokens) : Option Program := do
  let t ← take (IntlBuiltin.Read.extensible ++ [.word "Intl"]) ts
  if let some u := take [.dot] t then
    let (x,u) ← word u
    let t ← IntlBuiltin.Read.ending (← take [.dot,.word "prototype",.rp] u)
    let [] ← IntlBuiltin.Read.ending (← take (IntlBuiltin.Read.parent ++
      IntlBuiltin.Read.ctorTokens x ++ [.dot,.word "prototype",.rp,.comma,
        .word "Object",.dot,.word "prototype"]) t) | none
    return .prototype x
  let t ← IntlBuiltin.Read.common [.word "Intl"] false ts
  let [] ← IntlBuiltin.Read.ending (← take (IntrinsicVerify.Read.assertion ++
    [.word "this",.dot,.word "Intl",.comma,.word "Intl"]) t) | none
  return .root

def check : Program → Bool
  | .root => true
  | .prototype x => IntlSurface.family x

def Listed : Program → Prop
  | .root => True
  | .prototype x => ∃ c, c ∈ IntlAPI.constructors ∧ c.key = x

structure Ids where
  global : ObjectId
  intl : ObjectId
  ctor : ObjectId
  object : ObjectId
  proto : ObjectId

variable {S : Type}

def Subject (h : Heap S) (d : Ids) (i : ObjectId) : Program → Prop
  | .root => i = d.intl
  | .prototype x => ValueSlot h d.intl x d.ctor ∧ PrototypeSlot h d.ctor i

def Path (strict : Bool) (h : Heap S) (d : Ids) (i : ObjectId) : Program → Prop
  | .root => TopLevel.Goal.thisValue d.global (.script strict) = .object d.global ∧
      Reads h d.global (key "Intl") (.object i) ∧ i = d.intl
  | .prototype x => Reads h d.intl (key x) (.object d.ctor) ∧
      Reads h d.ctor (key "prototype") (.object i)

structure Live (h : Heap S) (d : Ids) (p : Program) (i : ObjectId) : Prop where
  intl : ValueSlot h d.global "Intl" d.intl
  object : ValueSlot h d.global "Object" d.object
  proto : PrototypeSlot h d.object d.proto
  subject : Subject h d i p
  openObject : ∃ o, h.node i = some o ∧ o.extensible = true ∧ o.prototype = some d.proto

structure Observed (strict : Bool) (h : Heap S) (d : Ids) (p : Program) (i : ObjectId) : Prop where
  intl : Reads h d.global (key "Intl") (.object d.intl)
  path : Path strict h d i p
  object : Reads h d.global (key "Object") (.object d.object)
  proto : Reads h d.object (key "prototype") (.object d.proto)
  extensible : IntrinsicIntegrity.API.extensible.exec Integrity.ordinary h (.object i) =
    some (.normal (flag true),h)
  parent : ∀ realm, Lineage.objectGet realm h (.object i) = some (.normal (.object d.proto),h)

theorem observed {h : Heap S} {d p i} (strict : Bool) (ok : Live h d p i) :
    Observed strict h d p i := by
  obtain ⟨o,node,ext,parent⟩ := ok.openObject
  refine ⟨HasSlot.read ok.intl,?_,HasSlot.read ok.object,HasSlot.read ok.proto,
    IntrinsicIntegrity.Open.executed ⟨o,node,ext⟩ .extensible,?_⟩
  · have hit := ok.subject
    cases p with
    | root =>
      change i = d.intl at hit
      subst i; exact ⟨rfl,HasSlot.read ok.intl,rfl⟩
    | prototype x =>
      change ValueSlot h d.intl x d.ctor ∧ PrototypeSlot h d.ctor i at hit
      exact ⟨HasSlot.read hit.1,HasSlot.read hit.2⟩
  · intro realm
    rw [Lineage.object_agrees]
    exact Lineage.direct_iff.mpr ⟨o,node,by rw [parent]; rfl⟩

def ids : Ids := ⟨0,1,2,4,5⟩
def target : Program → ObjectId
  | .root => 1
  | .prototype _ => 3

def initial (p : Program) : Heap Unit :=
  let plain : Object := {prototype := some 5}
  let global := {plain with properties := [(key "Intl",.data (.object 1) true false true),
    (key "Object",.data (.object 4) true false true)]}
  let ns := match p with
    | .root => plain
    | .prototype x => plain.put (key x) (.data (.object 2) true false true)
  let fn := fun (j : ObjectId) => plain.put (key "prototype") (.data (.object j) false false false)
  ⟨[global,ns,fn 3,plain,fn 5,{}],()⟩

theorem live (p : Program) : Live (initial p) ids p (target p) := by
  refine ⟨⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,Object.own_put _ _ _⟩,?_,?_⟩
  · cases p with
    | root => rfl
    | prototype => exact ⟨⟨_,rfl,Object.own_put _ _ _⟩,⟨_,rfl,Object.own_put _ _ _⟩⟩
  · cases p <;> exact ⟨_,rfl,rfl,rfl⟩

def Verified (strict : Bool) (p : Program) : Prop :=
  Listed p ∧ (∀ (S : Type) (h : Heap S) d i, Live h d p i → Observed strict h d p i) ∧
    Observed strict (initial p) ids p (target p)

theorem verified {p} (strict : Bool) (ok : check p = true) : Verified strict p := by
  refine ⟨?_,fun _ _ _ _ start => observed strict start,observed strict (live p)⟩
  cases p with
  | root => trivial
  | prototype => exact IntlSurface.registered ok

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified strict ok⟩

end JsProof.Test262.IntlParent
