import Test262ClassNativeOctets

/-!
Initialize a fixed Uint8Array through explicit super, then preserve the
prototype link through two private byte writes. Slot reads cannot alter
the prototype or invoke user code in this source grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Installed Memory)
open Heritage (World Builtin Arg Body Fault Input Birth)
open TypedArrays (Element Fixed)

def fixed (w : World) (i n : Nat) : Fixed := ⟨i,w.heap.nodes.length,.uint8,n⟩

def stores (p : Stores) : Option Unit := do
  let w ← prepare "Uint8Array" p.name (.typed .uint8)
  let (cls,_) ← Heritage.bodyFor w p.name
  guard (Heritage.linked w cls)
  let (.ok i,t) := Heritage.explicitCall w cls.ctor (.natural p.count) | none
  let some obj := t.heap.node i | none
  guard (decide (obj.prototype = some cls.proto))
  guard (Octets.checked p (fixed t i p.count))

def Stored (p : Stores) := ∃ w cls body receipt i t obj,
  prepare "Uint8Array" p.name (.typed .uint8) = some w ∧
  Heritage.bodyFor w p.name = some (cls,body) ∧ Heritage.linked w cls = true ∧
  SuperCall.Evaluates (Heritage.operations cls.ctor w.root.ctor (.natural p.count))
    cls.ctor {world := w} receipt ∧ Heritage.close receipt = (.ok i,t) ∧
  Heritage.native w w.root.ctor (.natural p.count) cls.ctor = (.ok i,t) ∧
  t.heap.node i = some obj ∧ obj.prototype = some cls.proto ∧
  Octets.Written p (fixed t i p.count)

theorem stored {p : Stores} (ok : stores p = some ()) : Stored p := by
  obtain ⟨w,prep,more⟩ := unpack ok
  obtain ⟨⟨cls,_⟩,found,more⟩ := unpack more
  obtain ⟨_,linked,more⟩ := unpack more
  cases out : Heritage.explicitCall w cls.ctor (.natural p.count) with
  | mk tag t =>
    rw [out] at more
    cases tag with
    | error => cases more
    | ok i =>
      obtain ⟨_,trace,eq⟩ := Heritage.explicit_trace w cls.ctor (.natural p.count)
      have closed := eq.symm.trans out
      rw [Heritage.forwarding] at out
      dsimp only at more
      cases obj : t.heap.node i with
      | none => rw [obj] at more;cases more
      | some =>
        rw [obj] at more
        obtain ⟨_,proto,check⟩ := unpack more
        exact ⟨_,_,_,_,_,_,_,prep,found,guarded linked,trace,closed,
          (Heritage.defaults_use_parent out).2,obj,of_decide_eq_true (guarded proto),
          Octets.observed (guarded check)⟩
end JsProof.Test262.ClassNative
