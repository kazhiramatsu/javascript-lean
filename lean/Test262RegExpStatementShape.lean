import Test262RegExpModifierRead
import Test262GeneratorMetaRealm
import ObjectGlobalFunction

/-! The empty declarations have no user code or observable hooks.
Keep the order of fresh identities and the observable shape of the
constructor and prototype. A function gets a writable prototype
slot. The default base class constructor has a read-only one. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpStatement
open Objects
open GeneratorMeta (hidden fn link)
open StringScripts (World)
open RegExpIterator (functionPrototype)

def base (i : ObjectId) : Object :=
  {prototype := some 0,properties := [hidden "constructor" (.object i) true]}

def ctor (name : String) (writable : Bool) (p : ObjectId) :=
  fn functionPrototype name 0 [link p writable]

def pair (h : World) (name : String) (ordinary : Bool) : ObjectId × ObjectId × World :=
  let next := h.nodes.length + 1
  if ordinary then
    let (f,t) := h.allocate (ctor name true next)
    let (p,u) := t.allocate (base f)
    (f,p,u)
  else
    let (p,t) := h.allocate (base next)
    let (f,u) := t.allocate (ctor name false p)
    (f,p,u)

structure Pair (h : World) (name : String) (ordinary : Bool) (f p : ObjectId) (u : World) : Prop where
  constructorFresh : h.node f = none
  prototypeFresh : h.node p = none
  distinct : f ≠ p
  creation : u.node f = some (ctor name ordinary p)
  back : u.node p = some (base f)
  order : if ordinary then f+1 = p else p+1 = f
  old : ∀ i o, h.node i = some o → u.node i = some o

theorem later (h : World) (one two : Object) :
    h.node ((h.allocate one).2.allocate two).1 = none := by
  cases old : h.node ((h.allocate one).2.allocate two).1 with
  | none => rfl
  | some =>
    have stayed := Heap.allocate_preserves old one
    rw [(h.allocate one).2.allocate_fresh two] at stayed
    cases stayed

theorem second_id (h : World) (one two : Object) :
    ((h.allocate one).2.allocate two).1 = h.nodes.length + 1 := by
  exact List.length_append

theorem linked (h : World) (name : String) (ordinary : Bool) :
    let (f,p,u) := pair h name ordinary
    Pair h name ordinary f p u := by
  cases ordinary with
  | true =>
    let ft := ctor name true (h.nodes.length + 1)
    let f := (h.allocate ft).1
    let t := (h.allocate ft).2
    have idx := second_id h ft (base f)
    refine ⟨h.allocate_fresh ft,later h ft (base f),?_,?_,t.node_allocate _,idx.symm,
      fun _ _ hit => Heap.allocate_preserves (Heap.allocate_preserves hit _) _⟩
    · exact fun eq => Nat.ne_of_lt (Nat.lt_succ_self _) (eq.trans idx)
    · have live := Heap.allocate_preserves (h.node_allocate ft) (base f)
      exact live.trans (congrArg (fun i => some (ctor name true i)) idx.symm)
  | false =>
    let pt := base (h.nodes.length+1)
    let p := (h.allocate pt).1
    let t := (h.allocate pt).2
    have idx := second_id h pt (ctor name false p)
    refine ⟨later h pt (ctor name false p),h.allocate_fresh pt,?_,t.node_allocate _,?_,idx.symm,
      fun _ _ hit => Heap.allocate_preserves (Heap.allocate_preserves hit _) _⟩
    · exact fun eq => Nat.ne_of_lt (Nat.lt_succ_self _) (eq.symm.trans idx)
    · have live := Heap.allocate_preserves (h.node_allocate pt) (ctor name false p)
      exact live.trans (congrArg (fun i => some (base i)) idx.symm)

end JsProof.Test262.RegExpStatement
