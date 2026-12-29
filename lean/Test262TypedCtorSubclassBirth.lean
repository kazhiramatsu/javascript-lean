import Test262ClassNativeConstruct
import Test262SymbolIdentity

/-!
Use the actual derived brand to call the ArrayBuffer parent. The
class builder contributes the prototype links. Its stored body is not
dispatched here. The explicit super call consumes the spread result.
The post-super exception preserves the allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorSubclass
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Heritage (World)
open Classes (Installed)
def speciesKey : Key := .symbol Symbols.Constant.species.id
def prepare : Option (World × Installed × ObjectId) := do
  let w ← ClassNative.prepare "ArrayBuffer" "GrossBuffer" (.buffer false)
  let (cls,_) ← Heritage.bodyFor w "GrossBuffer"
  let target ← w.heap.node cls.ctor
  let (getter,h) := w.heap.allocate {}
  let t := h.setNode cls.ctor (target.put speciesKey (.accessor (some getter) none false true))
  return ({w with heap:=t},cls,getter)

def abrupt (getter : Nat) : Calls Classes.Memory := fun i _ args h =>
  if i = getter ∧ args = [] then
    let (x,t) := h.allocate {}
    (.throwValue (.object x),t)
  else (.typeError,h)

def trap (w : World) (c : Installed) (getter : Nat) :=
  get (abrupt getter) w.heap c.ctor speciesKey (.object c.ctor) 1

def didThrow (w : World) : Outcome Classes.Memory V :=
  let (x,t) := w.heap.allocate {}
  (Objects.Completion.throwValue (.object x),t)

def tailCall (armed : Bool) (id : Nat) (t : World) : Outcome Classes.Memory V :=
  if armed then didThrow t else (.normal (.object id),t.heap)

def birth (n : Nat) : Option Unit := do
  let (w,c,g) ← prepare
  guard (decide (w.base = .buffer false))
  guard (Heritage.linked w c)
  let o ← w.heap.node c.ctor
  guard (decide (o.own speciesKey = some (.accessor (some g) none false true)))
  let (.ok _,_) ← some (Heritage.explicitCall w c.ctor (.natural n)) | none
  return ()

structure Birth (n : Nat) (w : World) (c : Installed) (g i : Nat) (t : World) : Prop where
  declaration : prepare = some (w,c,g)
  base : w.base = .buffer false
  getter : Get (abrupt g) w.heap c.ctor speciesKey (.object c.ctor) 1 (didThrow w)
  original : Heritage.fromConstructor w.heap c.ctor = some c.proto
  superCall : ∃ trace, SuperCall.Evaluates
    (Heritage.operations c.ctor w.root.ctor (.natural n)) c.ctor {world:=w} trace ∧
    Heritage.close trace = (.ok i,t)
  fresh : w.heap.node i = none
  brands : Reach t.heap i c.proto ∧ Reach t.heap i w.root.proto
  parent : t.births = (i,.buffer false n)::w.births
  returned : tailCall false i t = (.normal (.object i),t.heap)
  blocked : tailCall true i t = didThrow t
theorem created {n : Nat} (ok : birth n = some ()) :
    ∃ w c g i t, Birth n w c g i t := by
  obtain ⟨⟨w,c,g⟩,ready,left⟩ := unpack ok
  obtain ⟨_,base,left⟩ := unpack left
  obtain ⟨_,link,left⟩ := unpack left
  obtain ⟨o,node,left⟩ := unpack left
  obtain ⟨_,own,left⟩ := unpack left
  obtain ⟨⟨status,t⟩,made,last⟩ := unpack left
  cases status with
  | error => cases last
  | ok i =>
    have ctor := of_decide_eq_true (guarded base)
    have call : Heritage.explicitCall w c.ctor (.natural n) = (.ok i,t) := Option.some.inj made
    obtain ⟨trace,runs,close⟩ := Heritage.explicit_trace w c.ctor (.natural n)
    rw [Heritage.forwarding] at call
    obtain ⟨_,native⟩ := Heritage.defaults_use_parent call
    obtain ⟨_,_,b,description,_,record⟩ := Heritage.native_allocation native
    rw [ctor] at description
    cases description
    obtain ⟨found,_,_,proto,parent⟩ := Heritage.links_valid (guarded link)
    have access := of_decide_eq_true (guarded own)
    refine ⟨w,c,g,i,t,ready,ctor,?_,found,⟨trace,runs,close.symm.trans (Option.some.inj made)⟩,
      (Heritage.native_fresh native).1,Heritage.native_preserves_heritage native found proto parent,
      record,rfl,rfl⟩
    have boom : abrupt g g (.object c.ctor) [] w.heap = didThrow w := by
      rw [abrupt,ite_eq_left ⟨rfl,rfl⟩]
      rfl
    rw [← boom]
    exact ⟨_,.own node access,.getter⟩
end JsProof.Test262.TypedCtorSubclass
