import Test262AssignmentVariableRead

/-!
The pinned Script global has an existing eval property. Fresh var
bindings are enumerable, writable and nonconfigurable. All declarations
are instantiated before the first statement and duplicates are kept.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentVariable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open Objects.Compound.Env (Record Context Resolves resolve_iff)
open Objects.Compound.Property (Expression)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)

def global : ObjectId := CompoundEnv.initial.nodes.length + 1

def initial : World :=
  let (id,h) := CompoundEnv.initial.allocate (ObjectBox.functionObject 1)
  let obj : Object  := {
    prototype := some ObjectBox.Brand.ordinary.prototype
    properties := [(key "eval",.data (.object id) true false true)] }
  (h.allocate obj).2

def scope : List Record := [.object global false]

def ctx := CompoundMissing.ctx

def varSlot := Descriptor.data .undef true true false

def declare (h : World) (name : String) : Option World := do
  let o ← h.node global
  if (o.own (key name)).isSome then return h
  guard o.extensible
  return h.setNode global (o.put (key name) varSlot)

def Command.hoist (h : World) : Command → Option World
  | .declare name _ => AssignmentVariable.declare h name
  | _ => some h

def prepare (h : World) : List Command → Option World
  | [] => some h
  | c::cs => do prepare (← c.hoist h) cs

inductive Instantiates : World → List Command → World → Prop where
  | done : Instantiates h [] h
  | next : c.hoist h = some t → Instantiates t cs u → Instantiates h (c::cs) u

variable {h t u : World} {o : Object} {x : String} {cs : List Command}

theorem previously {d : Descriptor} (node : h.node global = some o)
    (old : o.own (key x) = some d) : declare h x = some h := by
  rw [declare,node]
  change (if (o.own (key x)).isSome then _ else _) = _
  rw [old];rfl

theorem hoisted (node : h.node global = some o) (fresh : o.own (key x) = none)
    (ok : declare h x = some t) :
    ∃ obj, t.node global = some obj ∧ obj.own (key x) = some varSlot ∧ declare t x = some t := by
  rw [declare,node] at ok
  change (if (o.own (key x)).isSome then _ else _) = _ at ok
  rw [fresh] at ok
  cases ext : o.extensible with
  | false =>
    change (guard (o.extensible = true) >>= _) = _ at ok
    rw [ext] at ok; cases ok
  | true =>
    change (guard (o.extensible = true) >>= _) = _ at ok
    rw [ext] at ok
    cases ok
    have found := Heap.node_setNode node (o.put (key x) varSlot)
    exact ⟨_,found,Object.own_put ..,previously found (Object.own_put ..)⟩

theorem prepare_iff : prepare h cs = some u ↔ Instantiates h cs u := by
  induction cs generalizing h with
  | nil =>
    constructor
    · intro ok; cases ok; exact .done
    · intro ok; cases ok; rfl
  | cons c cs ih =>
    rw [prepare]
    constructor
    · intro ok
      obtain ⟨_,first,more⟩ := unpack ok
      exact .next first (ih.mp more)
    · intro ok
      cases ok with
      | next first more => exact repack first (ih.mpr more)

def read (strict : Bool) (x : String) : Expression State := fun h =>
  let c := ctx strict x
  Objects.Compound.chain (Objects.Compound.Env.resolve c h scope) fun owner t =>
    Objects.Compound.chain (Objects.Compound.Env.read c t owner) fun pair u =>
      some (.normal pair.2,u)

def receiver (strict : Bool) (x : String) : Expression State := fun h =>
  Objects.Compound.chain (read strict x h) fun v t => do
    let .object i := v | none
    guard (global < i)
    return (.normal v,t)

def Target.get (strict : Bool) : Target → Expression State
  | .binding x => read strict x
  | .member x k => fun h =>
    Objects.Compound.chain (receiver strict x h) fun base t =>
      Objects.Compound.chain (Objects.Compound.Property.read CompoundAccess.plain t (base,k))
        fun pair u => some (.normal pair.2,u)

def Atom.get (strict : Bool) : Atom → Expression State
  | .literal v => constant v
  | .read target => target.get strict
  | .construct => fun h => do
    let (obj,t) ← ObjectBox.applyObject h .construct .undef
    return (.normal obj,t)
  | .fields pairs => fun h =>
    let (obj,t) := ObjectBox.literalObject h pairs
    some (.normal obj,t)
end JsProof.Test262.AssignmentVariable
