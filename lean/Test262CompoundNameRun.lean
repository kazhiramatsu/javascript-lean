import Test262CompoundNameRead
import ObjectRules

/-!
The assignment driver carries the function metadata heap and one mutable
binding. Its outer node list is empty throughout. Object identities are
issued by FunctionMetadata.instantiate in the nested heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundName
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Actions Operator)
open FunctionMetadata (State FunctionValue ascii instantiate textValue)
abbrev World := Heap State

def Kind.function (kind : Kind) : FunctionValue :=
  ⟨(match kind with
      | .arrow => .arrow
      | .regular => .regular
      | .classValue => .classValue),none,[],true⟩

def Program.start (p : Program) : World :=
  { extra := ({} : State).put p.x true (.primitive p.initial) }

def rhs (k : Kind) (h : World) (hint : Option Text) : Option (Outcome State V) := do
  let (id,s) ← instantiate h.extra k.function (hint.getD []) .data
  return (.normal (.object id),{h with extra := s})

def actions (x : String) (k : Kind) : Actions State String String where
  resolve h := some (.normal x,h)
  read h r := do
    let v ← h.extra.read r
    return (.normal (r,v),h)
  anonymous := true
  identifier r := some (ascii r)
  rhs := rhs k
  apply := fun _ _ _ _ => none
  write h r v := do
    let s ← h.extra.assign r v
    return (.normal (),{h with extra := s})

def Program.actions (p : Program) := CompoundName.actions p.x p.kind

def calls : Calls Classes.Memory := fun _ _ _ h => (.typeError,h)

def Program.observe (p : Program) (h : World) : Option Unit := do
  let (.object id) ← h.extra.read p.x | none
  let (.normal observed,_) ← get calls h.extra.h id (key "name") (.object id) 1 | none
  guard (decide (observed = textValue p.expected))

def Program.run (p : Program) : Option World := do
  guard p.op.logical
  let (.normal _,t) ← Objects.Compound.run p.actions p.op p.start | none
  p.observe t
  return t

def Program.check (p : Program) := p.run.isSome

theorem cell (s : State) (x : String) (v : V) :
    (s.put x true v).cell x = some ⟨true,v⟩ := by
  change FunctionMetadata.fetch x ((x,⟨true,v⟩)::s.names) = _
  rw [FunctionMetadata.fetch,ite_eq_left rfl]

theorem read_back (s : State) (x : String) (v : V) :
    (s.put x true v).read x = some v := by
  rw [State.read,cell]; rfl

theorem initial_get (p : Program) :
    p.actions.read p.start p.x = some (.normal (p.x,.primitive p.initial),p.start) := by
  change ((p.start.extra.read p.x).bind fun v => some (Completion.normal (p.x,v),p.start)) = _
  have h : p.start.extra.read p.x = some (.primitive p.initial) := read_back _ _ _
  rw [h]; rfl

theorem short (p : Program) (skip : p.op.skip (.primitive p.initial) = true) :
    Objects.Compound.run p.actions p.op p.start = some (.normal (.primitive p.initial),p.start) :=
  Objects.Compound.short_circuit (left := p.x) (t := p.start) rfl (initial_get p) skip

theorem named (p : Program) (logical : p.op.logical = true) :
    Objects.Compound.name p.actions p.x p.op = some (ascii p.x) := by
  cases op : p.op with
  | binary => rw [op] at logical; cases logical
  | _ => rfl
end JsProof.Test262.CompoundName
