import Test262CallSyntax
import Test262AsyncDelegateClass

/-! Resolve method identity and receiver before evaluating arguments.
The prototype, constructor and constructed instance have separate
addresses. The getter uses its actual receiver for the private brand
check. Reading a stored reference again does not bind its receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.ArgumentCalls
open Objects (Key Descriptor Object)
open AsyncDelegate (prototypeKey methodKey brand generatorDescriptor)

def classStore (stat hidden : Bool) : Classes.Store :=
  let ctor : Object := {properties := [(prototypeKey,.data (.object 1) false false false)]}
  let member := generatorDescriptor hidden
  let proto := if stat then ({} : Object) else {properties := [(methodKey,member)]}
  {nodes := [if stat then ctor.put methodKey member else ctor,proto,
    {prototype := some 1},{},{}],extra := {}}

def methodStore (stat hidden : Bool) : Option Classes.Store := do
  let h := classStore stat hidden
  if !hidden then return h
  let (.normal (),t) := Classes.install h ⟨brand stat,0,"method"⟩ (.method 3) | none
  return t

def getterCall : Objects.Calls Classes.Memory
  | 4,.object id,[],h =>
    match Classes.findSlot h ⟨id,0,"method"⟩ with
    | some (.method f) => (.normal (.object f),h)
    | _ => (.typeError,h)
  | _,_,_,h => (.typeError,h)

def readObject (h : Classes.Store) (id : Nat) (key : Key) : Option Nat := do
  let (.normal (.object f),_) ← Objects.get getterCall h id key (.object id) 2 | none
  return f

def owner : Form → Option (Classes.Store × Nat)
  | .object => some (⟨[{properties := [(methodKey,.fresh (.object 3))]},{},{},{}],{}⟩,0)
  | .classMethod _ stat hidden => do
    let h ← methodStore stat hidden
    let id ← if hidden || stat then some (brand stat) else readObject h 0 prototypeKey
    return (h,id)
  | _ => none

structure Selected where
  id : Nat
  base : Option Nat
  saved : Option Nat
  deriving DecidableEq

def select (form : Form) (route : Route) : Option Selected := do
  match route with
  | .direct =>
    match form with
    | .declaration | .expression _ => return ⟨3,none,none⟩
    | _ => none
  | _ =>
    let (h,id) ← owner form
    let f ← readObject h id methodKey
    -- The body touches only the arguments object and its counter.
    -- Hence the second method read sees the same method store.
    let saved ← if route == .memberThenSave then do
        let again ← readObject h id methodKey
        pure (some again)
      else pure none
    return ⟨f,if route == .extract then none else some id,saved⟩

theorem private_receiver (stat : Bool) :
    ∃ h, methodStore stat true = some h ∧
      Objects.get getterCall h (brand stat) methodKey (.object (brand stat)) 2 =
        some (.normal (.object 3),h) := by
  cases stat <;> exact ⟨_,rfl,rfl⟩

theorem wrong_brand {h : Classes.Store} {id : Nat}
    (miss : Classes.findSlot h ⟨id,0,"method"⟩ = none) :
    getterCall 4 (.object id) [] h = (.typeError,h) := by
  rw [getterCall,miss]

theorem class_target (expression stat hidden : Bool) :
    select (.classMethod expression stat hidden) .member =
      some ⟨3,some (if hidden || stat then brand stat else 1),none⟩ := by
  cases stat <;> cases hidden <;> rfl

theorem class_extracted (expression stat hidden : Bool) :
    select (.classMethod expression stat hidden) .extract = some ⟨3,none,none⟩ := by
  cases stat <;> cases hidden <;> rfl

theorem selection {form : Form} {route : Route} {picked : Selected}
    (hit : select form route = some picked) :
    picked.id = 3 ∧ (route = .memberThenSave → picked.saved = some picked.id) := by
  cases form with
  | declaration | expression | object =>
    cases route <;> cases hit <;> exact ⟨rfl,by intro eq; cases eq <;> rfl⟩
  | classMethod _ s h =>
    cases s <;> cases h <;> cases route <;> cases hit <;>
      exact ⟨rfl,by intro eq; cases eq <;> rfl⟩

end JsProof.Test262.ArgumentCalls
