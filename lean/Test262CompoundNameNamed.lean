import Test262CompoundNameRun

/-!
The allocated identity is fresh in the function heap. Only assignment
changes the binding. A subsequent name read hits a non-enumerable own
data slot and cannot reach any getter, regardless of the call hooks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundName
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open FunctionMetadata (State ascii instantiate textValue)

/-- The constructor path additionally allocates its prototype. The
fallback is proved unreachable by allocation below. -/
def Program.spawn (p : Program) : World :=
  { extra := ((instantiate p.start.extra p.kind.function (ascii p.x) .data).getD
      (0,p.start.extra)).2 }

def Program.final (p : Program) : World :=
  { extra := p.spawn.extra.put p.x true (.object 0) }

theorem allocation (p : Program) :
    instantiate p.start.extra p.kind.function (ascii p.x) .data = some (0,p.spawn.extra) ∧
    p.start.extra.h.node 0 = none ∧
    p.spawn.extra.names = p.start.extra.names ∧
    p.actions.rhs p.start (some (ascii p.x)) = some (.normal (.object 0),p.spawn) := by
  obtain ⟨_,_,_,k,_⟩ := p
  cases k <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem assigned (p : Program) :
    p.actions.write p.spawn p.x (.object 0) = some (.normal (),p.final) := by
  have b : p.spawn.extra.cell p.x = some ⟨true,.primitive p.initial⟩ := by
    rw [State.cell,(allocation p).2.2.1]
    exact cell _ _ _
  change ((p.spawn.extra.assign p.x (.object 0)).bind fun s =>
    some (Completion.normal (),{p.spawn with extra := s})) = _
  rw [State.assign,b]
  rfl

theorem assigned_value (p : Program) :
    p.final.extra.read p.x = some (.object 0) := read_back _ _ _

theorem descriptor (p : Program) :
    Search p.final.extra.h 0 (key "name") 1
      (some ⟨0,.data (textValue (ascii p.x)) false false true⟩) := by
  apply search_iff.mpr
  obtain ⟨_,_,_,k,_⟩ := p
  cases k <;> rfl

theorem observation (p : Program) (call : Calls Classes.Memory) :
    Get call p.final.extra.h 0 (key "name") (.object 0) 1
      (.normal (textValue (ascii p.x)),p.final.extra.h) := by
  apply get_iff.mpr
  rw [Objects.get,(descriptor p).run]; rfl

theorem continued (p : Program) (logical : p.op.logical = true)
    (go : p.op.skip (.primitive p.initial) = false) :
    Objects.Compound.Executes p.actions p.op p.start (.normal (.object 0),p.final) := by
  apply (Objects.Compound.logical_iff logical).mpr
  refine ⟨p.x,p.start,p.x,.primitive p.initial,p.start,rfl,initial_get p,
    .inr ⟨go,p.spawn,?_,assigned p⟩⟩
  rw [named p logical]
  exact (allocation p).2.2.2
end JsProof.Test262.CompoundName
