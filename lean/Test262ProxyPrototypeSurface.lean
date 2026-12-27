import Test262ProxyPrototypeInternal

/-!
Object and Reflect handle a false completion differently. Instanceof
consults [[GetPrototypeOf]] at each step. Exhaustion cannot certify an
instanceof result or a missing proxy operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyPrototype
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def adapt (reflect : Bool) (i : ObjectId) (m : Method) (v : V) (t : World) : Option Action := do
  if reflect then return ok t v
  match m with
  | .set | .prevent =>
    if ← asFlag v then return ok t (.object i)
    return bad t (.returnedFalse m)
  | _ => return ok t v

def query (s : World) (req : Request) : Option (ObjectId × Query × World) := do
  let (.object i,t) ← s.term [] req.owner | none
  match req.op,req.argument with
  | .get,none => return (i,.get,t)
  | .set,some p =>
    let (v,t) ← t.term [] p
    return (i,.set (← asProto v),t)
  | .extensible,none => return (i,.extensible,t)
  | .prevent,none => return (i,.prevent,t)
  | _,_ => none

def invoke (s : World) (req : Request) : Option Action := do
  let (i,q,t) ← query s req
  let answer ← runMethod t i q
  proceed answer (adapt req.reflect i q.method)

inductive Invoked (s : World) (req : Request) : Action → Prop where
  | abrupt : query s req = some (i,q,t) → Executed t i q (.abrupt e,es,final) →
    Invoked s req (.abrupt e,es,final)
  | result : query s req = some (i,q,t) → Executed t i q (.normal v,es,u) →
    adapt req.reflect i q.method v u = some out →
    Invoked s req (prepend es out)

theorem invoke_iff {s req out} : invoke s req = some out ↔ Invoked s req out := by
  constructor
  · intro ok'
    rw [invoke] at ok'
    obtain ⟨⟨i,q,t⟩,args,ok'⟩ := unpack ok'
    obtain ⟨⟨v,es,u⟩,ran,ok'⟩ := unpack ok'
    cases v with
    | abrupt => cases ok'; exact .abrupt args (runMethod_iff.mp ran)
    | normal =>
      rw [proceed] at ok'
      obtain ⟨_,changed,ok'⟩ := unpack ok'
      cases ok'; exact .result args (runMethod_iff.mp ran) changed
  · intro done
    rw [invoke]
    cases done with
    | abrupt args ran =>
      refine repack args ?_; exact repack (runMethod_iff.mpr ran) rfl
    | result args ran changed =>
      refine repack args ?_; refine repack (runMethod_iff.mpr ran) ?_
      rw [proceed]; exact repack changed rfl

def walk (expected : ObjectId) : Nat → World → ObjectId → Option Action
  | 0,_,_ => none
  | fuel+1,s,i => do
    let answer ← runMethod s i .get
    proceed answer fun v t => do
      let some parent ← asProto v | return ok t (flag false)
      if parent == expected then return ok t (flag true)
      walk expected fuel t parent

def instanceOf (s : World) (x ctor : String) : Option Action := do
  let start ← s.idOf [] x
  let c ← s.idOf [] ctor
  let expected ← find c s.actors
  walk expected (s.heap.nodes.length + 1) s start

def evaluate (s : World) : Expr → Option Action
  | .data a => do
    let (v,t) ← s.term [] a
    return ok t v
  | .proxy target handler => do
    let (v,t) ← s.term [] target
    let (p,t) ← t.wrap v handler
    return ok t p
  | .handler m =>
    let (i,t) := s.register [(m,.getterThrows)]
    some (ok t (.object i))
  | .request req => invoke s req
  | .instanceOf x ctor => instanceOf s x ctor

inductive Evaluated (s : World) : Expr → Action → Prop where
  | data : s.term [] a = some (v,t) → Evaluated s (.data a) (ok t v)
  | proxy : s.term [] target = some (v,u) → u.wrap v handler = some (p,t) →
      Evaluated s (.proxy target handler) (ok t p)
  | handler : Evaluated s (.handler m)
      (ok (s.register [(m,.getterThrows)]).2 (.object (s.register [(m,.getterThrows)]).1))
  | request : Invoked s req out → Evaluated s (.request req) out
  | instanceOf : ProxyPrototype.instanceOf s x ctor = some out → Evaluated s (.instanceOf x ctor) out

theorem evaluate_iff {s e out} : evaluate s e = some out ↔ Evaluated s e out := by
  constructor
  · intro done
    cases e with
    | data =>
      rw [evaluate] at done
      obtain ⟨⟨_,_⟩,hit,done⟩ := unpack done
      cases done; exact .data hit
    | proxy =>
      rw [evaluate] at done
      obtain ⟨⟨_,_⟩,read,done⟩ := unpack done
      obtain ⟨⟨_,_⟩,created,done⟩ := unpack done
      cases done; exact .proxy read created
    | handler => cases done; exact .handler
    | request => exact .request (invoke_iff.mp done)
    | instanceOf => exact .instanceOf done
  · intro done
    cases done with
    | data hit => rw [evaluate]; exact repack hit rfl
    | proxy read created => rw [evaluate]; refine repack read ?_; exact repack created rfl
    | handler => rfl
    | request invoked => exact invoke_iff.mpr invoked
    | instanceOf hit => exact hit
end JsProof.Test262.ProxyPrototype
