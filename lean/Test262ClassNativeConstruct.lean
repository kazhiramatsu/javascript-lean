import Test262ClassNativeRead

/-!
Shared delegation to the heritage constructor machine. An observation
needs a successful construction, a fresh receiver, both prototype links
and the exact native birth record. Unsupported evaluation cannot supply
an expected error.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Installed Memory)
open Heritage (World Builtin Arg Body Fault Input Birth)
open TypedArrays (Element Fixed)

def prepare (parent child : String) (base : Builtin) (body : Body := .default) : Option World := do
  let w ← Heritage.initial ⟨parent,base,[]⟩
  w.install ⟨child,parent,false,body⟩

def create (w : World) (x : String) (arg : Arg) : Option (ObjectId × Birth × World) := do
  let (.ok id,t) ← Heritage.attempt w x arg | none
  let (i,b)::_ := t.births | none
  guard (decide (i = id))
  return (id,b,t)

def failWith (w : World) (x : String) (e : Heritage.Failure) : Option World := do
  let (.error (.thrown error),t) ← Heritage.attempt w x .absent | none
  guard (decide (e = error))
  return t

def Built (w : World) (x : String) (arg : Arg) (id : ObjectId) (b : Birth) (t : World) :=
  ∃ cls body input u sent, Heritage.bodyFor w x = some (cls,body) ∧
    Heritage.evalArg w arg = some (input,u) ∧ body.supplied input = some sent ∧
    Heritage.superId u cls.ctor = some u.root.ctor ∧
    Heritage.native u u.root.ctor sent cls.ctor = (.ok id,t) ∧
    Heritage.describe u.base sent = some (.ok b) ∧
    t.births = (id,b)::u.births ∧ u.heap.node id = none ∧
    Heritage.fromConstructor u.heap cls.ctor = some cls.proto ∧
    Objects.Reach t.heap id cls.proto ∧ Objects.Reach t.heap id u.root.proto

variable {w t : World} {x : String} {arg : Arg} {e : Heritage.Failure} {id : ObjectId} {b : Birth}

theorem created (ok : create w x arg = some (id,b,t)) : Built w x arg id b t := by
  obtain ⟨⟨result,u⟩,hit,more⟩ := unpack ok
  cases result with
  | error => cases more
  | ok i =>
    obtain ⟨cls,body,input,v,find,evalArg,linked,constructed⟩ := Heritage.attempted.mp hit
    obtain ⟨sent,forward,parent,ran⟩ := Heritage.successful_parent constructed
    obtain ⟨_,_,birth,describe,_,record⟩ := Heritage.native_allocation ran
    obtain ⟨ctor,_,_,node,edge⟩ := Heritage.links_valid linked
    obtain ⟨fresh,a,c⟩ := Heritage.successful_edges constructed ctor node edge
    dsimp only at more
    rw [record] at more
    obtain ⟨_,_,done⟩ := unpack more
    cases done
    exact ⟨_,_,_,_,_,find,evalArg,forward,parent,ran,describe,record,fresh,ctor,a,c⟩

theorem failed (ok : failWith w x e = some t) :
    Heritage.attempt w x .absent = some (.error (.thrown e),t) := by
  obtain ⟨⟨r,u⟩,ran,more⟩ := unpack ok
  cases r with
  | ok => cases more
  | error why =>
    cases why with
    | unsupported => cases more
    | thrown =>
      obtain ⟨_,expected,done⟩ := unpack more
      cases of_decide_eq_true (guarded expected)
      cases done
      exact ran
end JsProof.Test262.ClassNative
