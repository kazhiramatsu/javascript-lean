import Test262IteratorShapeMember

/-!
No helper instance is assumed. The ordinary access and invocation
machine constructs a specific object, then the ordinary instance test
walks its prototype chain from the first parent. Only the five lazy
operations enter here and none executes its callback at creation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Cell Memory Response data root)
open IteratorStream (Env)

def inputs : Arguments → Option IteratorStream.Argument
  | .limit n => some (.limit n)
  | .arrow rhs none => some (.callback {exit := rhs} none)
  | _ => none

def create (h : Memory) (m : Method) (a : Arguments) : Option (ObjectId × Memory) := do
  let (.object i,t) := generate h | none
  let arg ← inputs a
  let (_, .normal (.object id),z) ← IteratorStream.invoke ordinary t i m arg | none
  guard (!(data z).invalid)
  return (id,z)

theorem created {h m a i z} (ok : create h m a = some (i,z)) :
    ∃ j t arg env, generate h = (.object j,t) ∧ inputs a = some arg ∧
      IteratorStream.Invoked ordinary t j m arg (env,.normal (.object i),z) ∧
      (data z).invalid = false := by
  unfold create at ok
  generalize generate h = found at ok
  obtain ⟨x,t⟩ := found
  cases x with
  | object j =>
    obtain ⟨arg,read,rest⟩ := unpack ok
    obtain ⟨⟨env,exit,u⟩,ran,rest⟩ := unpack rest
    cases exit with
    | normal v =>
      cases v with
      | object id =>
        obtain ⟨_,valid,eq⟩ := unpack rest
        cases eq
        exact ⟨j,t,arg,env,rfl,read,IteratorStream.invoked ran,
          IteratorTrace.false_of_guard valid⟩
      | _ => cases rest
    | _ => cases rest
  | _ => cases ok

def result (h : Memory) (m : Method) (a : Arguments) : Option Memory := do
  guard m.suspends
  let (id,z) ← create h m a
  let test ← hasInstance z iterCtor id
  guard test
  return z

def ResultIsIterator (h : Memory) (m : Method) (a : Arguments) (z : Memory) :=
  m.suspends = true ∧ ∃ id, create h m a = some (id,z) ∧ hasInstance z iterCtor id = some true

theorem result_iff {h m a z} : result h m a = some z ↔ ResultIsIterator h m a z := by
  constructor
  · intro ok
    obtain ⟨_,lazy,rest⟩ := unpack ok
    obtain ⟨⟨id,t⟩,made,rest⟩ := unpack rest
    obtain ⟨value,got,rest⟩ := unpack rest
    obtain ⟨_,valid,eq⟩ := unpack rest
    cases eq
    exact ⟨guarded lazy,id,made,(guarded valid) ▸ got⟩
  · rintro ⟨lazy,id,made,got⟩
    have guardOK : (guard m.suspends : Option Unit) = some () := by rw [lazy];rfl
    exact repack guardOK (repack made (repack got rfl))

theorem ResultIsIterator.parent {h m a z} (ok : ResultIsIterator h m a z) :
    ∃ id parent, create h m a = some (id,z) ∧
      (∀ ops, Get ops z iterCtor (key "prototype") (.object iterCtor)
        z.nodes.length (.normal (.object parent),z)) ∧ Reach z id parent := by
  obtain ⟨_,id,made,chain⟩ := ok
  obtain ⟨p,get,walk⟩ := instance_path chain
  exact ⟨id,p,made,get,walk.mp rfl⟩
end JsProof.Test262.IteratorShape
