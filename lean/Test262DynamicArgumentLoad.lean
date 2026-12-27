import Test262LiveCertificate
import Test262ModuleDynamicLoad

/-!
Each request has its own closed, passive dependency. A self re-export is allowed. Link, instantiate, order and run its actual source using live bindings, exclude thenable namespaces, and read each expected property from the resulting environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument
open Values
open ModuleLive
open Objects.Assign (bind_some_iff)

structure Namespace where
  src : UnitSource
  slots : Env
  deriving Repr

theorem guard_ok {b : Bool} {u : Unit} (h : (guard (f := Option) (b = true)) = some u) : b = true := by
  cases b with
  | false => cases h
  | true => rfl

def passive (owner : String) : Cmd → Bool
  | .declaration _ (.variable (some (.literal ..))) | .declaration _ (.lexical _ (.literal ..))
  | .publish .. | .empty => true
  | .forward _ r _ => decide (r = { name := owner })
  | _ => false

def Namespace.db (m : Namespace) := database [m.src]

def Namespace.read (m : Namespace) (key : String) :=
  member m.db m.slots key (.space m.src.name)

def host (caller : String) (f : Modules.File) : ModuleDynamic.Host := ⟨caller,none,[f]⟩

def load (caller : String) (f : Modules.File) : Option Namespace := do
  guard ((host caller f).valid f.name)
  let unit ← Parse.one f
  guard (decide (unit.name = f.name) && unit.code.all (passive f.name))
  let slots ← complete [unit] f.name
  guard (decide (ModuleLive.lookup (database [unit]) f.name "then" = some .absent))
  return ⟨unit,slots⟩

structure Loaded (caller : String) (f : Modules.File) (m : Namespace) : Prop where
  valid : (host caller f).valid f.name = true
  sourceText : Parse.one f = some m.src
  name : m.src.name = f.name
  closed : m.src.code.all (passive f.name) = true
  linked : Modules.Links m.db f.name .ready
  evaluated : ∃ start sorted,
    instantiate m.db [m.src] = some start ∧
    Orders [m.src] [] [.visit f.name] sorted ∧
    exactOrder [m.src] sorted = true ∧
    Runs m.db start sorted m.slots
  noThen : ModuleLive.lookup m.db f.name "then" = some .absent

theorem loaded {caller f m} (h : load caller f = some m) : Loaded caller f m := by
  unfold load at h
  obtain ⟨_,valid,h⟩ := bind_some_iff.mp h
  obtain ⟨unit,parsed,h⟩ := bind_some_iff.mp h
  obtain ⟨_,permitted,h⟩ := bind_some_iff.mp h
  obtain ⟨result,ran,h⟩ := bind_some_iff.mp h
  obtain ⟨_,thenKey,h⟩ := bind_some_iff.mp h
  cases h
  have ok := guard_ok permitted
  rw [Bool.and_eq_true] at ok
  unfold complete at ran
  dsimp only at ran
  cases step : Modules.link (database [unit]) f.name with
  | none => rw [step] at ran; cases ran
  | some status =>
    rw [step] at ran
    cases status with
    | invalid | missing | ambiguous => cases ran
    | ready =>
      change (instantiate (database [unit]) [unit] >>= _) = _ at ran
      obtain ⟨start,initialized,h⟩ := bind_some_iff.mp ran
      obtain ⟨sorted,ordered,executed⟩ := bind_some_iff.mp h
      exact ⟨guard_ok valid,parsed,of_decide_eq_true ok.1,ok.2,Modules.link_sound step,
        ⟨start,sorted,initialized,(plan_ok ordered).1,(plan_ok ordered).2,runs executed⟩,
        of_decide_eq_true (guard_ok thenKey)⟩

structure Claim where
  key : String
  expected : Datum
  deriving Repr

def Claim.agrees (m : Namespace) (c : Claim) : Bool :=
  match m.read c.key with
  | some (.value (.scalar d)) => Harness.same d c.expected
  | _ => false

theorem Claim.observed {m c} (h : Claim.agrees m c = true) :
    m.read c.key = some (.value (.scalar c.expected)) := by
  unfold Claim.agrees at h
  cases step : m.read c.key with
  | none => rw [step] at h; cases h
  | some v =>
    rw [step] at h
    cases v with
    | raised => cases h
    | value item =>
      cases item with
      | scalar d =>
        have eq := (Harness.same_iff d c.expected).mp h
        rw [eq]
      | callable | space | globalObject => cases h

end JsProof.Test262.DynamicArgument
