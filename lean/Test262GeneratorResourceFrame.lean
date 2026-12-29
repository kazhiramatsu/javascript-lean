import ObjectGeneratorResource
import Test262ModuleResourceMethod
import Test262GeneratorMetaRealm

/-!
A single lexical using declaration inside a generator. Preserve the
lookup, receiver and ordinary data-property descriptor across pauses.
Synchronous and asynchronous protocols share this object model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorResource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Generator.Scope (Boundary Saved)
open ModuleResource (Mode ops)
open Resources (Entry Invocation)

structure Program where
  asynchronous : Bool
  hint : Resources.Kind
  symbol : Resources.Kind
  initial : Bool
  assigned : Bool
  done : Option Bool
  snapshots : List Bool
  deriving Repr, Lean.ToExpr

def Program.mode (p : Program) := Mode.select p.hint p.symbol

def disposed := key "disposed"

abbrev Memory := Resources.State Unit

def memory (kind : Resources.Kind) (initial : Bool) : Memory :=
  let h := ModuleResource.literal kind
  let r : Object := {prototype := some 2,properties := [(.symbol (ops.symbol kind),
    Descriptor.fresh (.object 1))]}
  h.setNode 0 (r.put disposed (.fresh (flag initial)))

def read (h : Memory) : Option Bool := do
  let (.normal (.primitive (.flag b)),_) ← Objects.get ops.call h 0 disposed (.object 0)
    h.nodes.length | none
  return b

def write (h : Memory) (c : Invocation) (assigned : Bool) : Option Memory := do
  guard (c.fn = 1 ∧ c.args = [])
  let .object receiver := c.thisArg | none
  let (.normal true,t) ← Objects.set ops.call h receiver disposed (flag assigned) c.thisArg
    h.nodes.length | none
  return t

def saved (mode : Mode) : Saved := ⟨mode.kind,mode.entry⟩

theorem captured (m : Mode) (initial : Bool) :
    let h := memory m.symbol initial
    Generator.Scope.enter ops m.kind 0 h = some (saved m,h) := by
  cases m with
  | sync | direct =>
    apply Generator.Scope.captured
    apply Resources.fetch_iff.mp
    rfl
  | adapted =>
    apply Generator.Scope.adapted (u:=memory .sync initial)
    all_goals apply Resources.fetch_iff.mp;rfl

theorem saved_target (m : Mode) : (saved m).target = some ModuleResource.call := by
  cases m <;> rfl

theorem lifetime (m : Mode) (before after : List Boundary)
    (live : Boundary.leave ∉ before) :
    Generator.Scope.trace (some (saved m)) before = some ([],some (saved m)) ∧
    Generator.Scope.trace (some (saved m)) (before ++ .leave::after) =
      some ([ModuleResource.call],none) :=
  ⟨Generator.Scope.retained before live _,Generator.Scope.once (saved_target m) before after live⟩

theorem read_memory (k : Resources.Kind) (initial : Bool) :
    Get ops.call (memory k initial) 0 disposed (.object 0) (memory k initial).nodes.length
      (.normal (flag initial),memory k initial) := by
  apply get_iff.mpr
  cases k <;> rfl

theorem written (k : Resources.Kind) (b v : Bool) :
    let h := memory k b
    Objects.Set ops.call h 0 disposed (flag v) (.object 0) h.nodes.length
      (.normal true,memory k v) := by
  apply set_iff.mpr
  cases k <;> rfl

theorem updated (k : Resources.Kind) (b v : Bool) :
    write (memory k b) ModuleResource.call v = some (memory k v) ∧
    read (memory k v) = some v := by
  cases k <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.GeneratorResource
