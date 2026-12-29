import Test262TemporalFutureSyntax

/-!
Resolve a constructor, a static method, or a method inherited by the
initialized receiver. A thrown RangeError is a fresh ordinary object.
Check its constructor in the same realm as the intrinsic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalFuture
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Ready)
open GeneratorMeta (ascii key V)

def holder (r : Realm) (p : Program) :=
  if p.op.member then r.prototype p.family else r.ctor

def callee (r : Realm) (p : Program) :=
  if p.op = .construct then r.ctor else r.fn

structure Live (r : Realm) (p : Program) (w : World S) : Prop where
  owner : TemporalBuiltin.ValueSlot w.heap r.root p.family.name r.ctor
  proto : TemporalBuiltin.PrototypeSlot w.heap r.ctor (r.prototype p.family)
  method : p.op ≠ .construct → TemporalBuiltin.ValueSlot w.heap (holder r p) p.op.name r.fn
  callable : r.calls (callee r p) = true
  create : r.calls r.ctor = true
  error : TemporalBuiltin.ValueSlot w.heap r.rangeProto "constructor" r.rangeCtor

variable {S : Type} {r : Realm} {p : Program} {w t : World S} {i : ObjectId}

theorem Live.preserved (h : Live r p w) (e : w.extendsHeap t) : Live r p t :=
  ⟨TemporalBrand.keeps e h.owner,TemporalBrand.keeps e h.proto,
    fun ne => TemporalBrand.keeps e (h.method ne),h.callable,h.create,
    TemporalBrand.keeps e h.error⟩

theorem Live.resolved (h : Live r p w) (strict : Bool) :
    TemporalBuiltin.Resolved strict w.heap r.root (callee r p) (target p.family p.op) := by
  apply TemporalBuiltin.resolved
  by_cases m : p.op = .construct
  · rw [callee,target,ite_eq_left m,ite_eq_left m]
    exact .ctor h.owner
  have method := h.method m
  rw [callee,target,ite_eq_right m,ite_eq_right m]
  unfold holder at method
  cases e : p.op.member with
  | true => rw [e] at method; exact .member h.owner h.proto method
  | false => rw [e] at method; exact .method h.owner method

theorem Live.lookup (pre : Live r p w) (ready : Ready r w p.family i)
    (instanceMethod : p.op.member = true) :
    ∀ call, Get call w.heap i (key p.op.name) (.object i) 2 (.normal (.object r.fn),w.heap) := by
  have ne : p.op ≠ .construct := by
    intro eq
    rw [eq] at instanceMethod
    cases instanceMethod
  obtain ⟨_,_,_,_,node⟩ := ready
  have prop := pre.method ne
  rw [holder,instanceMethod] at prop
  obtain ⟨_,base,own⟩ := prop
  exact fun _ => ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.data⟩

theorem Live.caught (pre : Live r p w) :
    ∃ t, TemporalInvalid.Caught r w t ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,slot,pres⟩ := World.push_state w (TemporalInvalid.rangeObject r) none
  obtain ⟨o,base,own⟩ := (pre.preserved pres).error
  refine ⟨_,⟨_,rfl,fresh,node,slot,?_⟩,pres⟩
  intro call
  exact ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.data⟩

namespace Example
open TemporalInvalid.Example (realm box)

def owner (op : Op) : Object :=
  let c := TemporalBuiltin.Example.owner 4
  if op.member || decide (op = .construct) then c
  else c.put (key op.name) (.data (.object 5) true false true)

def world (p : Program) : World Unit :=
  ⟨⟨[box p.family.name 3,{}, {},owner p.op,box p.op.name 5,{},box "constructor" 7,{}],()⟩,
    fun _ => none,0⟩

theorem live (p : Program) : Live realm p (world p) := by
  refine ⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨owner p.op,rfl,?_⟩,?_,?_,rfl,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩⟩
  · cases p.op <;> rfl
  · intro ne
    cases m : p.op.member with
    | true =>
      rw [holder,m]
      exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
    | false =>
      rw [holder,m]
      refine ⟨owner p.op,rfl,?_⟩
      rw [owner,m,decide_eq_false ne]
      exact Object.own_put _ _ _
  · unfold callee
    split <;> rfl

end Example

end JsProof.Test262.TemporalFuture
