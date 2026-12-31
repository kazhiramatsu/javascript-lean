import Test262ArgumentCalleeAccess

/-! Two descriptor reads are separated by another call. Each snapshot is a fresh ordinary object. Reading the getter and setter fields returns the shared function itself, without invoking it. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentCallee
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionSurface (read has own call)
open ArgumentScripts (calleeKey)
open PrototypeGlobals (thrower root parent)

def source := enter third.2 .strictTwo
def snapshot (x : ObjectId × Store) :=
  (FunctionStorage.capture x.2 x.1 calleeKey).getD (root,x.2)

def known := snapshot source
def current := enter known.2 .strictTwo
def fields := snapshot current

theorem copies :
    FunctionStorage.Captured source.2 source.1 calleeKey known.1 known.2 ∧
    FunctionStorage.Captured current.2 current.1 calleeKey fields.1 fields.2 ∧
    source.1 ≠ current.1 ∧ known.1 ≠ fields.1 := by
  refine ⟨FunctionStorage.captured ?_,FunctionStorage.captured ?_,?_,?_⟩
  · rfl'
  · rfl'
  · decide
  · decide

def canonical := read known.2 known.1 (key "get")

theorem selected : canonical = some (.object thrower) ∧
    HasRead known.2 known.1 (key "get") (.object thrower) ∧
    HasRead fields.2 fields.1 (key "get") (.object thrower) ∧
    HasRead fields.2 fields.1 (key "set") (.object thrower) := by
  refine ⟨?_,get_iff.mpr ?_,get_iff.mpr ?_,get_iff.mpr ?_⟩ <;> rfl'

def reflectCaller : Option V := do
  let obj ← current.2.node current.1
  match obj.own caller with
  | none => return .undef
  | some _ => none

theorem missing : current.2.node current.1 = some (arguments .strictTwo) ∧
    (arguments .strictTwo).own caller = none ∧ reflectCaller = some .undef :=
  ⟨(fresh ..).2.1,rfl,rfl⟩

def property (k : String) (b : Bool) := decide (has fields.2 fields.1 (key k) = some b)

def ExistsField (k : String) (b : Bool) :=
  ∃ h, Search fields.2 fields.1 (key k) 4 h ∧ h.isSome = b

theorem field_entry {k b} (ok : property k b = true) : ExistsField k b :=
  FunctionSurface.has_search (of_decide_eq_true ok)

end JsProof.Test262.ArgumentCallee
