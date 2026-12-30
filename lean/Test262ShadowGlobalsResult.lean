import Test262ShadowGlobalsInstall
import Test262ShadowGlobalsOrdinary
import Test262ShadowBase

/-!
Three distinct host contracts, matching the three Test262 observations.
Ordinary is intentionally limited to the default link and legacy accessor.
The other two quantify over host visibility and extensions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowGlobals
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)

inductive Scenario where
  | available
  | config (miss failedDelete : Text)
  | ordinary (results : List Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  functionType : Text
  scenario : Scenario
  deriving Repr, Lean.ToExpr

def matchesHost (mode : Nat) : Scenario → Bool
  | .available => decide (mode = 0)
  | .config a b => decide (mode = 1 ∧ a = [] ∧ b = [])
  | .ordinary xs => decide (mode = 2 ∧ xs = [true,true,true,true,true])

def approved (mode : Nat) (p : Program) :=
  decide (p.functionType = ascii "function") && matchesHost mode p.scenario

def Availability :=
  (∀ k ∈ catalogue, Text.Characters '\'' ((k ++ endText).map Char.ofNat) k [')']) ∧
  ∀ (value : Bindings) (extra : Object) (visible expose : Text → Bool),
    (∀ k ∈ catalogue, visible k = true → expose k = true) →
    (catalogue.filter visible).filter (own (install value expose extra catalogue)) =
      catalogue.filter visible

/-- The first filter collects no descriptor. The second returns false
or undefined at each turn, including the saved reference tested last.
Both arrays passed to join are therefore empty. -/
def Configurable :=
  ∀ (value : Bindings) (extra : Object) (expose : Text → Bool)
    (h : Realm) (id : ObjectId) (names : List Text),
    Policy extra → h.node id = some (install value expose extra catalogue) →
    names.filter (missed (install value expose extra catalogue)) = [] ∧
      ∃ t, Clears id (order names) h t ∧
        ∃ q, t.node id = some q ∧ ∀ k ∈ order names, q.own (.string k) = none

theorem configurable : Configurable := by
  intro value extra expose h id names allowed atId
  obtain ⟨empty,t,steps⟩ := config_result (conforming value expose allowed _) atId names
  obtain ⟨q,done,removed,_⟩ := steps.finalState atId
  exact ⟨empty,t,steps,q,done,removed⟩

def Ordinary :=
  Lineage.direct initial 4 = some (.normal (.object 0),initial) ∧
  (initial.node 4).map Object.extensible = some true ∧
  atReceiver initial (varKey "constructor") = some (.normal (.object 1),initial) ∧
  atReceiver initial (varKey "Object") = some (.normal (.object 1),initial) ∧
  Writes (ShadowBase.num 2) (ShadowBase.num 1) (ShadowBase.num 2)

def Probes (mode : Nat) : Scenario → Prop
  | .available => mode = 0 ∧ Availability
  | .config a b => (mode = 1 ∧ a = [] ∧ b = []) ∧ Configurable
  | .ordinary xs => (mode = 2 ∧ xs = [true,true,true,true,true]) ∧ Ordinary

theorem probes_iff : matchesHost mode s = true ↔ Probes mode s := by
  cases s with
  | available =>
    rw [matchesHost,decide_eq_true_eq]
    exact ⟨fun h => ⟨h,fun _ yes => splice yes,comparison⟩,fun h => h.1⟩
  | config =>
    rw [matchesHost,decide_eq_true_eq]
    exact ⟨fun h => ⟨h,configurable⟩,fun h => h.1⟩
  | ordinary =>
    obtain ⟨a,b,c,d⟩ := observations
    rw [matchesHost,decide_eq_true_eq]
    exact ⟨fun h => ⟨h,a,b,c,d,writes ..⟩,fun h => h.1⟩

def Observed (mode : Nat) (p : Program) :=
  p.functionType = ascii "function" ∧
    ShadowBase.Born ShadowBase.realm ShadowBase.fresh ShadowBase.initial ∧
    Probes mode p.scenario

theorem approved_iff : approved mode p = true ↔ Observed mode p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,probes_iff]
  exact ⟨fun h => ⟨h.1,ShadowBase.created _,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

end JsProof.Test262.ShadowGlobals
