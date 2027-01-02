import FlowResizePrototypeSetter
import FlowResizeRestoredCells

/-! Assign to the inherited accessor by ordinary traversal. Once the
prototype changes, the ordinary chain can resolve the inherited key
while the exotic numeric path bypasses it. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizePrototype
open TypedRABPrototype (realm receiver changed accessor call initial)
open Objects.Prototypes (legacyKey)
open Objects.Proxies (inert)
open Objects.Assign (indexKey)
open Objects.Resizable (Block)
open Flow.OrdinaryAccess (lookup unchanged get get_iff set set_iff)
open Flow.PrototypeGraph (silent silent_iff)
open Flow.Linear (machine)
open DataViewFlow (Trace)
variable {p : TypedRABPrototype.Program} {le live : Bool} {b t : Block} {v : Objects.Value}

structure Installed (p : TypedRABPrototype.Program) : Prop where
  key : TypedArrayIndex.Classified legacyKey .ordinary
  found : Trace (Flow.OrdinaryAccess.lookup 1 legacyKey 4) (realm p) (some ⟨4,accessor⟩) (realm p)
  invoked : Trace (legacy inert silent (.object 1) (.object 7)) (realm p) (.normal .undef) (changed p)
  assigned : Trace (set dispatch 1 legacyKey (.object 7) (.object 1) 4)
    (realm p) (.normal true) (changed p)
  output : (changed p).node 1 = some {receiver with prototype := some 7}
  inherited : Trace (Flow.OrdinaryAccess.lookup 1 (indexKey p.index) 2) (changed p)
    (some ⟨7,.fresh (.primitive (.text p.inherited))⟩) (changed p)

theorem installed_iff : Installed p ↔ TypedRABPrototype.Installed p := by
  constructor
  · intro h
    exact ⟨h.key,Objects.search_iff.mpr (unchanged.mp (Flow.VM.execution_iff.mp h.found)).1,
      (legacy_iff silent_iff _ _).mp (Flow.VM.execution_iff.mp h.invoked),
      Objects.set_iff.mpr ((set_iff dispatches _ _ _ _ _).mp (Flow.VM.execution_iff.mp h.assigned)),
      h.output,Objects.search_iff.mpr (unchanged.mp (Flow.VM.execution_iff.mp h.inherited)).1⟩
  · intro h
    exact ⟨h.key,Flow.VM.execution_iff.mpr (unchanged.mpr ⟨Objects.search_iff.mp h.found,rfl⟩),
      Flow.VM.execution_iff.mpr ((legacy_iff silent_iff _ _).mpr h.invoked),
      Flow.VM.execution_iff.mpr ((set_iff dispatches _ _ _ _ _).mpr (Objects.set_iff.mp h.assigned)),
      h.output,Flow.VM.execution_iff.mpr (unchanged.mpr ⟨Objects.search_iff.mp h.inherited,rfl⟩)⟩

def Seen (p : TypedRABPrototype.Program) (le : Bool) (b : Block) (live : Bool) (v : Objects.Value) :=
  let a := TypedRABRestored.snap .int8 le p.count b
  Trace (TypedStorage.has a (indexKey p.index) 2) (changed p) live (changed p) ∧
    TypedStorage.Read call a (changed p) (indexKey p.index) (.object 1) 2 (.normal v) (changed p)

theorem seen_iff : Seen p le b live v ↔ TypedRABPrototype.Seen p le b live v :=
  and_congr TypedStorage.has_iff TypedStorage.read_iff

end JsProof.Test262.ResizePrototype
