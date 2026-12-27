import Test262PromiseTailSpecies

/-!
Both branches create a settled native source. A pair of sibling callbacks is registered on the same source. The finally path captures one species selection and invokes then for a separate selection before the instanceof assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTail
open AsyncPromiseFinally (Constructor Route Cause constructPromise immediate)
open PromiseMethod (Pair Tag)
open Async (Outcome)

inductive Subscription where
  | inherit (role : Route)
  | sibling (observer : Bool)
  deriving Repr

def Subscription.route : Subscription → Route
  | .inherit r => r
  | .sibling _ => .observer true

def Subscription.encode (r : Subscription) (child : Pair) : Tag :=
  match r with
  | .inherit action => action.target child
  | .sibling _ => .reaction child (.thenPair (.callback []) (.callback []))

def Subscription.mark (r : Subscription) (s : State) (child : Pair) :=
  match r with
  | .inherit _ => s.observers
  | .sibling b => s.observers ++ [(child.dest,b)]

def register (s : State) (source : Nat) (kind : Subscription) : Option (Pair × State) := do
  let (chosen,t) ← lookupSpecies s source
  let child := t.world.fresh
  let next := constructPromise t.core chosen kind.route.cause
  let world ← next.world.listen source child.dest (kind.encode child)
  let call := AsyncPromiseFinally.Call.mk source kind.route child true kind.route.arguments.length
  let core := {next with world, calls := next.calls ++ [call]}
  return (child,{t with core, observers := kind.mark t child})

def resolveFrom (s : State) (family : Constructor) (id : Nat) : Option (Nat × State) := do
  let actual ← s.core.constructorOf id
  let ownerId ← owner actual
  let desired ← owner family
  if ownerId == desired then return (id,s)
  let (dest,t) ← immediate s.core family .cleanup (.fulfilled (.promise id))
  return (dest,s.withCore t)

theorem reuse (s : State) (family : Constructor) (id c : Nat)
    (known : s.core.constructorOf id = some family) (owned : owner family = some c) :
    resolveFrom s family id = some (id,s) := by
  rw [resolveFrom,known]
  change ((owner family).bind _) = _
  rw [owned]
  change (if c == c then some (id,s) else _) = _
  have e : (c == c) = true := Nat.beq_refl _
  rw [e]
  rfl

theorem crossing (s : State) (id : Nat) (known : s.core.constructorOf id = some .subclass) :
    resolveFrom s .native id = do
      let (dest,t) ← immediate s.core .native .cleanup (.fulfilled (.promise id))
      return (dest,s.withCore t) := by
  rw [resolveFrom,known]
  rfl

def asserted (s : State) (dest : Nat) : List InstanceCheck → Bool
  | [] => true
  | c :: rest =>
    let got := (s.core.constructorOf dest).bind fun family => instanceOf family c.derived
    got == some c.expected && asserted s dest rest

def start (s : State) (source : Nat) : File → Option State
  | .cleanup _ _ claims => do
    let (family,t) ← lookupSpecies s source
    let (cap,u) ← register {t with saved := some family} source (.inherit .cleanup)
    guard (asserted u cap.dest claims)
    return u
  | .siblings .. => do
    let (_,t) ← register s source (.sibling false)
    let (_,u) ← register t source (.sibling true)
    return u

def File.cause : File → Cause
  | .cleanup seed .. => if seed then .reject else .resolve
  | .siblings .. => .explicit

def File.launch (f : File) : Option State := do
  let (source,s) ← immediate {} .native f.cause (Async.outcome f.initial Async.undef)
  start {core := s} source f

end JsProof.Test262.PromiseTail
