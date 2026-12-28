import Test262WithEvalReference
import ObjectAssignBox
import Test262BlockAbruptSequence

/-!
Evaluation of with applies ToObject before extending the environment. Every completion restores the prior lexical chain while retaining the heap of the body. Error IDs 13 and 14 are distinguished tags outside the allocated projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithCapture
open Objects
open GeneratorMeta (key ascii num flag unpack repack)
open WithEval (environment globalScope)

abbrev Record := Compound.Env.Record
abbrev Chain := List Record
abbrev V := Objects.Value

structure Closure where
  name : String
  saved : Chain
  owner : Record

structure Memory where
  inner : Option V := none
  outer : Option V := none
  code : List (Nat × Closure) := []
  boxes : List (Nat × V) := []

abbrev Store := Heap Memory

structure State where
  chain : Chain := [globalScope]
  heap : Store

abbrev Action := TryFlow.Action State V

def data (name : String) (v : V) := (key name,Descriptor.fresh v)

def variableSlot (name : String) (v : V) := (key name,Descriptor.data v true true false)

def make (globals props : List (Key × Descriptor)) : State :=
  { heap := ⟨[{properties := globals},{properties := props}],{}⟩ }

def ctx (name : String) : Compound.Env.Context Memory :=
  { WithEval.context Memory name with
    load := fun h i =>
      if name = "x" then
        match i with
        | 0 => h.extra.inner
        | 1 => h.extra.outer
        | _ => none
      else none }

def badObject : V := .object 13
def referenceError : V := .object 14

def remember (m : Memory) (id : Nat) (value : V) :=
  { m with boxes := (id,value)::m.boxes }

def operations := Assign.ordinary (ctx "x").calls (Assign.freshBox (fun _ => none) remember)

def under (input : V) (body : Action) : Action := fun s => do
  let ⟨result,t,_⟩ ← (Assign.toObject input).run operations s.heap
  match result with
  | .typeError => pure (.thrown badObject,⟨s.chain,t⟩)
  | .throwValue e => pure (.thrown e,⟨s.chain,t⟩)
  | .normal id =>
    let (r,u) ← body ⟨.object id true :: s.chain,t⟩
    pure (r.fill .undef,⟨s.chain,u.heap⟩)

theorem restored {v body s e t} (ok : under v body s = some (e,t)) :
    t.chain = s.chain := by
  obtain ⟨⟨result,h,events⟩,_,ok⟩ := unpack ok
  cases result with
  | normal =>
    obtain ⟨⟨r,u⟩,_,ok⟩ := unpack ok
    cases ok; rfl
  | _ => cases ok; rfl

theorem under_object {id body s r t}
    (ran : body (State.mk (.object id true::s.chain) s.heap) = some (r,t)) :
    under (.object id) body s = some (r.fill .undef,⟨s.chain,t.heap⟩) :=
  repack (x := ⟨.normal id,s.heap,[]⟩) rfl (repack ran rfl)

theorem nullish (body : Action) (s : State) :
    under (.primitive .null) body s = some (.thrown badObject,s) ∧
    under .undef body s = some (.thrown badObject,s) := ⟨rfl,rfl⟩

def load (name : String) (owner : Record) (s : State) :=
  WithEval.fetch (ctx name) s.chain owner s.heap

def assign (name : String) (owner : Record) (rhs : Chain → WithEval.RHS Memory)
    (s : State) :=
  WithEval.assign (ctx name) s.chain owner (rhs s.chain) s.heap

def constant (v : V) : Chain → WithEval.RHS Memory := fun _ h => some (v,h)

def write (name : String) (owner : Record) (rhs : Chain → WithEval.RHS Memory)
    (declaration : Bool := false) : Action := fun s => do
  let (v,h) ← assign name owner rhs s
  pure (.normal (if declaration then none else some v),⟨s.chain,h⟩)

def normal (body : Action) (s : State) : Option State := do
  let (.normal _,t) ← body s | none
  pure t

theorem normal_iff {body s t} :
    normal body s = some t ↔ ∃ v, body s = some (.normal v,t) := by
  constructor
  · intro ok
    obtain ⟨⟨r,u⟩,ran,ok⟩ := unpack ok
    cases r with
    | normal v => cases ok;exact ⟨v,ran⟩
    | _ => cases ok
  · rintro ⟨_,ran⟩
    exact repack ran rfl

end JsProof.Test262.WithCapture
