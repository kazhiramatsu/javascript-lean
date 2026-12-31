import Test262ArgumentCalleeIdentity

/-! Both property lookups must resolve to the first getter function. The caller assertion about the returned descriptor is separate from the ordinary Get on a different activation. -/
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

structure Inspector where
  missing : Bool
  getter : Bool
  setter : Bool
  deriving Lean.ToExpr

def compares (k : String) := decide (read fields.2 fields.1 (key k) = canonical)

def inspect (i : Inspector) :=
  decide (reflectCaller = some (undefOrNull i.missing)) &&
  (property "get" i.getter && (property "set" i.setter && (compares "get" && compares "set")))

def Inspected (i : Inspector) :=
  reflectCaller = some (undefOrNull i.missing) ∧
  ExistsField "get" i.getter ∧ ExistsField "set" i.setter ∧
  HasRead known.2 known.1 (key "get") (.object thrower) ∧
  HasRead fields.2 fields.1 (key "get") (.object thrower) ∧
  HasRead fields.2 fields.1 (key "set") (.object thrower)

theorem compared {k} (ok : compares k = true) :
    HasRead fields.2 fields.1 (key k) (.object thrower) :=
  FunctionSurface.read_get ((of_decide_eq_true ok).trans selected.1)

theorem inspected {i} (ok : inspect i = true) : Inspected i := by
  obtain ⟨a,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,r⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨c,r⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp r
  exact ⟨of_decide_eq_true a,field_entry b,field_entry c,selected.2.1,compared d,compared e⟩

inductive Program where
  | simple (a : Access)
  | combined (a : Access) (i : Inspector)
  deriving Lean.ToExpr

def check : Program → Bool
  | .simple a => access a
  | .combined a i => access a && inspect i

def Verified : Program → Prop
  | .simple a => Accessed a
  | .combined a i => Accessed a ∧ Inspected i

theorem verified {p} (ok : check p = true) : Verified p := by
  cases p with
  | simple a => exact accessed ok
  | combined a i =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨accessed a,inspected b⟩

end JsProof.Test262.ArgumentCallee
