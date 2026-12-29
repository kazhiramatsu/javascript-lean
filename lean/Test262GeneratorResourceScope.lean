import Test262GeneratorResourceFrame

/-!
The captured entry lives in the suspended context, independent of
the resource property. A successful exit consumes it exactly once,
records the call and retains the updated heap.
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

structure Frame where
  heap : Memory
  entry : Option Saved := none
  calls : List Invocation := []
  marks : List Bool := []

def initial (k : Resources.Kind) (v : Bool) : Frame := {heap:=memory k v}

def snapshot (fr : Frame) : Option Frame := do
  let b ← read fr.heap
  return {fr with marks:=List.append fr.marks [b]}

def capture (k : Resources.Kind) (fr : Frame) : Option Frame := do
  guard (fr.entry.isNone)
  let (s,h) ← Generator.Scope.enter ops k 0 fr.heap
  return {fr with heap:=h,entry:=some s}

def suspend (b : Boundary) (fr : Frame) : Option Frame := do
  let (none,entry) ← Generator.Scope.take fr.entry b | none
  return {fr with entry}

def leave (m : Mode) (v : Bool) (fr : Frame) : Option Frame := do
  guard (fr.entry = some (saved m))
  let (some c,none) ← Generator.Scope.take fr.entry .leave | none
  let t ← write fr.heap c v
  return {fr with heap:=t,entry:=none,calls:=List.append fr.calls [c]}

def live (m : Mode) (initial : Bool) (marks : List Bool) : Frame :=
  ⟨memory m.symbol initial,some (saved m),[],marks⟩

theorem entered (m : Mode) (v : Bool) (marks : List Bool) :
    capture m.kind {(initial m.symbol v) with marks} = some (live m v marks) := by
  unfold capture
  dsimp only [initial]
  rw [captured]; rfl

theorem suspended (fr : Frame) : suspend .suspendYield fr = some fr ∧
    suspend .suspendAwait fr = some fr := ⟨rfl,rfl⟩

def final (m : Mode) (v : Bool) (marks : List Bool) : Frame :=
  ⟨memory m.symbol v,none,[ModuleResource.call],marks⟩

theorem left (m : Mode) (b v : Bool) (marks : List Bool) :
    leave m v (live m b marks) = some (final m v marks) ∧
    leave m v (final m v marks) = none ∧
    snapshot (final m v marks) = some (final m v (marks ++ [v])) := by
  cases m <;> exact ⟨rfl,rfl,rfl⟩

def invoke (v : Bool) : Resources.Invoke Unit := fun c h => do
  return (.ok .undef,← write h c v)

theorem sync_disposed (b v : Bool) :
    Resources.Drained 2 (invoke v) [Mode.sync.entry] (.ok Objects.Value.undef)
      (memory .sync b) (.ok .undef,memory .sync v) :=
  .normal rfl rfl .nil

theorem resumed (m : Mode) (v : Bool) :
    let (c,h) := Resources.continueWith 2 {todo:=[]} (.ok .undef) true (memory m.symbol v)
    c.hasAwaited = true ∧ Resources.next c = .done (.ok .undef) ∧ h = memory m.symbol v :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Test262.GeneratorResource
