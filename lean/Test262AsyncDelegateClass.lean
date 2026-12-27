import Test262AsyncDelegateSyntax
import Test262ClassPrivate

/-!
Closed function selection precedes the first generator request. The
constructor, prototype, instance, async generator method and public
getter have distinct reserved identities 0 through 4. Only private
instance forms execute new C(). Ordinary property selection is shared
with the object kernel. The class frame is disjoint from the delegate's
ordinary object graph. No script compares references across the frames.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate
open Objects (Key Descriptor Object)

def genKey := Key.string [103,101,110]
def privateKey := Key.string [35,103,101,110]
def prototypeKey := Key.string [112,114,111,116,111,116,121,112,101]
def methodKey := Key.string [109,101,116,104,111,100]

def generatorDescriptor (hidden : Bool) : Descriptor :=
  if hidden then .accessor (some 4) none false true else .data (.object 3) true false true

def classHeap (static hidden : Bool) : Classes.Store :=
  let ctor : Object := {properties := [(prototypeKey,.data (.object 1) false false false)]}
  let member := generatorDescriptor hidden
  let prototype : Object := if static then {} else {properties := [(genKey,member)]}
  let instanceNode : Object := if hidden && !static then {prototype := some 1} else {}
  {nodes := [if static then ctor.put genKey member else ctor,prototype,instanceNode,{},{}],
   extra := {}}

def brand (static : Bool) := if static then 0 else 2

def installClass (static hidden : Bool) : Option Classes.Store := do
  let h := classHeap static hidden
  if !hidden then return h
  let (.normal (),t) := Classes.install h ⟨brand static,0,"gen"⟩ (.method 3) | none
  return t

def forwardPrivate : Objects.Calls Classes.Memory
  | 4,.object id,[],h =>
    match Classes.findSlot h ⟨id,0,"gen"⟩ with
    | some (.method fn) => (.normal (.object fn),h)
    | _ => (.typeError,h)
  | _,_,_,h => (.typeError,h)

def readObject (h : Classes.Store) (id : Nat) (key : Key) : Option Nat := do
  let (.normal (.object result),_) ← Objects.get forwardPrivate h id key (.object id) 2 | none
  return result

def noPublicKey (h : Classes.Store) (id : Nat) : Bool :=
  match h.node id with
  | none => false
  | some target => (target.own privateKey).isNone

structure Selection where
  fn : Nat
  receiver : Option Nat
  checked : List Nat
  deriving DecidableEq

def selectClass (static hidden : Bool) : Option Selection := do
  let h ← installClass static hidden
  if hidden then
    let proto ← readObject h 0 prototypeKey
    let checked := if static then [proto,0] else [proto,0,2]
    guard (checked.all (noPublicKey h))
    let target := brand static
    return ⟨← readObject h target genKey,some target,checked⟩
  let target ← if static then some 0 else readObject h 0 prototypeKey
  return ⟨← readObject h target genKey,none,[]⟩

def select : Form → Option Selection
  | .declaration | .expression _ => some ⟨3,none,[]⟩
  | .object => do
    let h : Classes.Store :=
      {nodes := [{properties := [(methodKey,.fresh (.object 3))]},{},{},{}],extra := {}}
    return ⟨← readObject h 0 methodKey,none,[]⟩
  | .classMethod _ s h => selectClass s h

def Form.selection : Form → Selection
  | .classMethod _ true true => ⟨3,some 0,[1,0]⟩
  | .classMethod _ false true => ⟨3,some 2,[1,0,2]⟩
  | _ => ⟨3,none,[]⟩

theorem selected (f : Form) : select f = some f.selection := by
  cases f with
  | classMethod _ s h => cases s <;> cases h <;> rfl
  | _ => rfl

theorem private_installed (s : Bool) :
    installClass s true =
      some (Classes.putSlot (classHeap s true) ⟨brand s,0,"gen"⟩ (.method 3)) := rfl

theorem wrong_brand {h : Classes.Store} {id : Nat}
    (miss : Classes.findSlot h ⟨id,0,"gen"⟩ = none) :
    forwardPrivate 4 (.object id) [] h = (.typeError,h) := by
  rw [forwardPrivate,miss]

theorem right_brand {h : Classes.Store} {id fn : Nat}
    (hit : Classes.findSlot h ⟨id,0,"gen"⟩ = some (.method fn)) :
    forwardPrivate 4 (.object id) [] h = (.normal (.object fn),h) := by
  rw [forwardPrivate,hit]

theorem generator_receiver (s : Bool) :
    ∃ h, installClass s true = some h ∧
      Objects.get forwardPrivate h (brand s) genKey (.object (brand s)) 2 =
        some (.normal (.object 3),h) ∧
      ∀ other, other ≠ brand s → forwardPrivate 4 (.object other) [] h = (.typeError,h) := by
  let h := Classes.putSlot (classHeap s true) ⟨brand s,0,"gen"⟩ (.method 3)
  refine ⟨h,private_installed s,?_,?_⟩
  · cases s <;> rfl
  · intro other apart
    apply wrong_brand
    have different : (⟨other,0,"gen"⟩ : Classes.Address) ≠ ⟨brand s,0,"gen"⟩ :=
      fun eq => apart (congrArg Classes.Address.receiver eq)
    unfold h
    rw [Classes.find_other _ different]
    rfl

end JsProof.Test262.AsyncDelegate
