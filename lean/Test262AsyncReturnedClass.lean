import Test262AsyncReturnedSyntax
import Test262ClassPrivate

/-!
Object.get selects an own or inherited public method. A bound call then supplies its saved receiver. The wrapper checks the private brand through the class kernel before passing the scalar argument onward. Constructor, prototype, instance, implementation and wrapper occupy slots 0 through 4. The closure and arguments identifiers are in distinct allocation domains.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open Values
open Objects (Key Descriptor Object)

def methodKey := Key.string [109,101,116,104,111,100]
def hiddenKey := Key.string [35,109,101,116,104,111,100]
def prototypeKey := Key.string [112,114,111,116,111,116,121,112,101]

def readMethod (h : Classes.Store) (id : Nat) : Option Nat := do
  let (.normal (.object fid),_) ←
    Objects.get (fun _ _ _ s => (.typeError,s)) h id methodKey (.object id) 2 | none
  return fid

def classHeap (static hidden : Bool) : Classes.Store :=
  let ctor : Object := {properties := [(prototypeKey,.data (.object 1) false false false)]}
  let member := Descriptor.data (.object (if hidden then 4 else 3)) true false true
  let proto : Object := if static then {} else {properties := [(methodKey,member)]}
  let instanceNode : Object := if static then {} else {prototype := some 1}
  {nodes := [if static then ctor.put methodKey member else ctor,proto,instanceNode,{},{}],
   extra := {}}

def privateAddress (id : Nat) : Classes.Address := ⟨id,0,"method"⟩

def prepare (static hidden : Bool) : Option Classes.Store := do
  let h := classHeap static hidden
  if !hidden then return h
  let (.normal (),s) := Classes.install h (privateAddress (brand static)) (.method 3) | none
  return s

def privateBody : Classes.Apply
  | 3,_,v,h => some (.normal v,h)
  | _,_,_,_ => none

def access (s : Classes.Store) (receiver : Receiver) (v : Datum) : Option Classes.Computed :=
  match receiver.id with
  | none => some (.typeError,s)
  | some id => Classes.privateCall privateBody s (privateAddress id) v

def objectLiteral : Classes.Store :=
  {nodes := [{properties := [(methodKey,.data (.object 3) true true true)]},{},{},{}],
    extra := {}}

def Head.dispatch (head : Head) (bound : Receiver) (v : Datum) :
    Option (Objects.Completion Datum) := do
  match head with
  | .declaration | .named => return .normal v
  | .object =>
    guard ((← readMethod objectLiteral 0) = 3)
    return .normal v
  | .klass _ static hidden =>
    let s ← prepare static hidden
    match ← readMethod s (brand static) with
    | 3 => return .normal v
    | 4 => return (← access s bound v).1
    | _ => none

theorem Head.dispatched (h : Head) (r : Receiver) (v : Datum) :
    h.dispatch r v = some (if h.allowed r then .normal v else .typeError) := by
  cases h with
  | declaration | named | object => rfl
  | klass _ s p => cases s <;> cases p <;> cases r <;> rfl

theorem access_missing (h : Classes.Store) (id : Nat) (v : Datum)
    (miss : Classes.findSlot h (privateAddress id) = none) :
    Classes.privateCall privateBody h (privateAddress id) v = some (.typeError,h) :=
  (Classes.wrong_brand privateBody h (privateAddress id) v miss).2.2

theorem accessible (static : Bool) :
    ∃ h, prepare static true = some h ∧
      Classes.findSlot h (privateAddress (brand static)) = some (.method 3) ∧
      (∀ id, id ≠ brand static → Classes.findSlot h (privateAddress id) = none) ∧
      (∀ id o, h.node id = some o → o.own hiddenKey = none) := by
  let s := classHeap static true
  let h := Classes.putSlot s (privateAddress (brand static)) (.method 3)
  refine ⟨h,?_,Classes.find_put ..,?_,?_⟩
  · cases static <;> rfl
  · intro id ne
    have diff : privateAddress (brand static) ≠ privateAddress id :=
      fun e => ne (congrArg Classes.Address.receiver e).symm
    unfold h
    rw [Classes.find_other _ (Ne.symm diff)]
    rfl
  · intro id o hit
    cases static <;> match id with
      | 0 | 1 | 2 | 3 | 4 => cases hit; rfl
      | _ + 5 => cases hit

end JsProof.Test262.AsyncReturned
