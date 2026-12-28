import Test262WithCaptureClosure
import Test262FunctionResolutionParse
import Test262ArgumentsMethods

/-!
Object Environment Records, the activated chain and its restoration use the existing WithCapture implementation. Saved closures retain object identities and observe those objects in the current heap. Global declarations and new implicit globals have different descriptor attributes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallWith
open Objects (Heap Object ObjectId Descriptor)
open GeneratorMeta (V flag key ascii num str fn unpack repack)
open WithCapture (Memory Store Record Chain Action data variableSlot ctx write load normal
  assign returning constant capture under close)
open WithEval (globalScope environment)
open BlockAbrupt (follow)
open FunctionResolution (string)
open Values (Text)
abbrev Machine := WithCapture.State

abbrev ReadValue := Machine → Option (V × Store)

def read (h : Store) (id : ObjectId) (x : String) : Option V := do
  let (.normal v,_) ← Objects.get (ctx x).calls h id (key x) (.object id) h.nodes.length | none
  pure v

/-- Each Script assigning result starts with an unresolvable reference.
Resolve before calling the function and create the sloppy global only
after successful return, preserving the heap returned by the call. -/
def save (rhs : ReadValue) : Action := fun s => do
  let (.normal none,h) ← Objects.Compound.Env.resolve (ctx "result") s.heap s.chain | none
  let (v,t) ← rhs ⟨s.chain,h⟩
  let (.normal (),u) ← Objects.Compound.Env.write (ctx "result") t globalScope v | none
  pure (.normal (some v),⟨s.chain,u⟩)

theorem resolution {rhs : ReadValue} {s r t} (ok : save rhs s = some (r,t)) :
    ∃ h v u, Objects.Compound.Env.Resolves (ctx "result") s.heap s.chain (.normal none,h) ∧
      rhs ⟨s.chain,h⟩ = some (v,u) ∧
      Objects.Compound.Env.write (ctx "result") u globalScope v = some (.normal (),t.heap) ∧
      r = .normal (some v) ∧ t.chain = s.chain := by
  obtain ⟨⟨first,h⟩,found,ok⟩ := unpack ok
  cases first with
  | normal a =>
    cases a with
    | some => cases ok
    | none =>
      obtain ⟨⟨v,u⟩,read,ok⟩ := unpack ok
      obtain ⟨⟨out,w⟩,stored,ok⟩ := unpack ok
      cases out with
      | normal x =>
        cases x
        cases ok
        exact ⟨h,v,u,Objects.Compound.Env.resolve_iff.mp found,read,stored,rfl,rfl⟩
      | _ => cases ok
  | _ => cases ok

def withName (owner : Record) (body : Action) : Action := fun s => do
  let (base,h) ← load "__obj" owner s
  under base body ⟨s.chain,h⟩

theorem restored {owner body s r t} (ok : withName owner body s = some (r,t)) :
    t.chain = s.chain := by
  obtain ⟨⟨base,h⟩,_,ok⟩ := unpack ok
  exact WithCapture.restored (v := base) (body := body) (s := ⟨s.chain,h⟩) ok

def underGlobal := withName globalScope

def failedDelete (s : Machine) : Option Machine := do
  let t ← WithEval.claim (ctx "__obj") s.chain globalScope s.heap
  let (.normal false,u) ← Objects.Deletion.remove t 0 (key "__obj") | none
  pure ⟨s.chain,u⟩

theorem denied {s t} (ok : failedDelete s = some t) :
    ∃ u node d, WithEval.claim (ctx "__obj") s.chain globalScope s.heap = some u ∧
      t = ⟨s.chain,u⟩ ∧ u.node 0 = some node ∧
      node.own (key "__obj") = some d ∧ d.configurable = false := by
  obtain ⟨u,resolved,ok⟩ := unpack ok
  obtain ⟨⟨status,h⟩,attempt,ok⟩ := unpack ok
  cases status with
  | normal b =>
    cases b with
    | true => cases ok
    | false =>
      cases ok
      obtain ⟨rfl,o,d,hit,entry,locked⟩ := (Objects.Deletion.remove_iff.mp attempt).denied
      exact ⟨_,o,d,resolved,rfl,hit,entry,locked⟩
  | _ => cases ok

def replaceObject (properties : List (Objects.Key × Descriptor)) (s : Machine) : Option Machine :=
  normal (write "__obj" globalScope (fun _ h =>
    let (id,t) := h.allocate {properties}
    some (.object id,t)) true) s

def getResult (s : Machine) : Option V := do
  let (r,_) ← load "result" globalScope s
  pure r

def codeAt (s : Machine) : Option WithCapture.Closure := do
  let (.object i,h) ← load "__func" globalScope s | none
  WithCapture.find i h.extra.code

def localCall (s : Machine) : Option (V × Store) := do
  let (.object i,h) ← capture "" "a" environment s.chain s.heap | none
  let c ← WithCapture.find i h.extra.code
  c.run h

end JsProof.Test262.CallWith
