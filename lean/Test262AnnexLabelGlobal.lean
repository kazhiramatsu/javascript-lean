import Test262AnnexLabelTree
import Test262GeneratorMetaCreate

/-!
In the projected fresh Script global, distinct names can be installed in source order (§16.1.7). Create fresh ordinary function and prototype objects with constructor back-references. The subset requires fresh names rather than redefining an existing property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexLabel
open GeneratorMeta (World key str num functionProto objectProto unpack repack)
open Objects (Object ObjectId)

structure Realm where
  globals : Object := {}
  functions : World := {helpers := .plain}

def install (r : Realm) (name : String) : Option Realm := do
  guard r.globals.extensible
  guard ((r.globals.own (key name)).isNone)
  let (id,functions) := r.functions.ordinary name
  let globals := r.globals.put (key name) (.data (.object id) true true false)
  pure ⟨globals,functions⟩

def instantiate : List String → Realm → Option Realm
  | [],r => some r
  | x::xs,r => do instantiate xs (← install r x)

inductive Instantiated : List String → Realm → Realm → Prop where
  | nil : Instantiated [] r r
  | cons : install r x = some u → Instantiated xs u t → Instantiated (x::xs) r t

theorem instantiate_iff {xs r t} : instantiate xs r = some t ↔ Instantiated xs r t := by
  induction xs generalizing r with
  | nil =>
    constructor
    · intro ok
      cases ok
      exact .nil
    · intro ok
      cases ok
      rfl
  | cons x xs ih =>
    constructor
    · intro ok
      obtain ⟨_,a,b⟩ := unpack ok
      exact .cons a (ih.mp b)
    · intro ok
      cases ok with
      | cons a b => exact repack a (ih.mpr b)

structure Bound (r : Realm) (name : String) (id proto : ObjectId) : Prop where
  binding : r.globals.own (key name) = some (.data (.object id) true true false)
  ordinary : r.functions.role id = .ordinary
  callable : (r.functions.role id).callable = true
  constructible : (r.functions.role id).constructible = true
  target : ∃ o, r.functions.heap.node id = some o ∧ o.prototype = some functionProto ∧
    o.own (key "name") = some (.data (str name) false false true) ∧
    o.own (key "length") = some (.data (num 0) false false true) ∧
    o.own (key "prototype") = some (.data (.object proto) true false false)
  prototype : ∃ p, r.functions.heap.node proto = some p ∧ p.prototype = some objectProto ∧
    p.own (key "constructor") = some (.data (.object id) true false true)

def first : Realm :=
  let r : Realm := {}
  let (id,w) := r.functions.ordinary "g"
  ⟨r.globals.put (key "g") (.data (.object id) true true false),w⟩

def ready : Realm :=
  let (id,w) := first.functions.ordinary "f"
  ⟨first.globals.put (key "f") (.data (.object id) true true false),w⟩

theorem installed : Instantiated ["g","f"] {} ready :=
  .cons (u := first) rfl (.cons rfl .nil)

def base := ({} : Realm).functions.heap.nodes.length

theorem metadata : Bound ready "g" (base+1) base ∧ Bound ready "f" (base+3) (base+2) ∧
    base+1 ≠ base+3 ∧ base ≠ base+2 :=
  ⟨⟨rfl,rfl,rfl,rfl,⟨_,rfl,rfl,rfl,rfl,rfl⟩,⟨_,rfl,rfl,rfl⟩⟩,
   ⟨rfl,rfl,rfl,rfl,⟨_,rfl,rfl,rfl,rfl,rfl⟩,⟨_,rfl,rfl,rfl⟩⟩,
   by decide,by decide⟩

end JsProof.Test262.AnnexLabel
