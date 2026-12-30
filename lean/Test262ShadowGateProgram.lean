import Test262ShadowGateRefusal

/-!
All potential failures in this group are synchronous. No successful
module request is authorized. One eval script initializes a fresh
global cell and reads it after a rejected new expression. This profile
assumes that the host permits those two successful compilations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowGate
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (Site V num str fresh initial realm construct validate)

def xKey := varKey "x"
def inner : Store :=
  let (i,t) := host.allocate {prototype := some 0}
  t.setNode i ({prototype := some 0 : Object}.put (varKey "globalThis")
    (.data (.object i) true false true))

def writeX (h : Store) (v : V) := Objects.set unused h spec xKey v specifier 2

def zero : Store := (writeX inner (num 0)).getD (.typeError,inner) |>.2

def NeverRun (want : Nat) :=
  Checked marked hooks host .undef (str "") .undef .evaluate true (.typeError,host) ∧
  Checked marked hooks inner receiver (str "globalThis.x = 0") .undef .evaluate false
    (.normal (.eval (ascii "globalThis.x = 0")),inner) ∧
  Get unused inner spec (varKey "globalThis") specifier 1 (.normal specifier,inner) ∧
  Objects.Set unused inner spec xKey (num 0) specifier 2 (.normal true,zero) ∧
  Checked marked hooks zero .undef (str "globalThis.x += 1;") .undef .evaluate true
    (.typeError,zero) ∧
  Checked marked hooks zero receiver (str "globalThis.x") .undef .evaluate false
    (.normal (.eval (ascii "globalThis.x")),zero) ∧
  Get unused zero spec (varKey "globalThis") specifier 1 (.normal specifier,zero) ∧
  Get unused zero spec xKey specifier 1 (.normal (num 0),zero) ∧ want = 0

theorem never_iff : NeverRun want ↔ want = 0 :=
  ⟨fun a => a.2.2.2.2.2.2.2.2,by
    rintro rfl
    exact ⟨.newTarget,.code rfl rfl,get_iff.mpr rfl,set_iff.mpr rfl,.newTarget,
      .code rfl rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩⟩

theorem increment_distinguishable : writeX zero (num 1) ≠ some (.normal true,zero) := by
  intro eq
  have observed := congrArg (fun out => out.bind fun r =>
    (get unused r.2 spec xKey specifier 1).map Prod.fst) eq
  change some (Objects.Completion.normal (num 1)) = some (Objects.Completion.normal (num 0)) at observed
  cases observed

inductive Scenario where
  | bogus (m : Method) (src : Text) (other : V)
  | nonString
  | badKey (want : Nat)
  | specifier (first second third : Nat)
  | newEval (isCtor : Bool) (want : Nat)
  | newImport (isCtor : Bool) (a b c d : Text)
  deriving Repr, Lean.ToExpr

def Scenario.method : Scenario → Method
  | .bogus m .. => m
  | .nonString | .newEval .. => .evaluate
  | _ => .importValue

def Scenario.helper : Scenario → Bool
  | .newEval .. | .newImport .. => true
  | _ => false

def Scenario.ok : Scenario → Bool
  | .bogus .. | .nonString => true
  | .badKey w => decide (w = 0)
  | .specifier x y z => decide (x = 1 ∧ y = 1 ∧ z = 1)
  | .newEval ctor want => decide (ctor = false ∧ want = 0)
  | .newImport ctor .. => decide (ctor = false)

def Scenario.Evidence : Scenario → Prop
  | .bogus m s y => InvalidReceiver m (.primitive (.text s)) y
  | .nonString => ∀ ops base, Refused host ops (badValues base) 8
  | .badKey w => ExportName w
  | .specifier x y z => Exposure x y z
  | .newEval ctor want => NotConstructor .evaluate ctor ∧ NeverRun want
  | .newImport ctor a b c d => NotConstructor .importValue ctor ∧
    Checked marked hooks host .undef (.primitive (.text a)) (.primitive (.text b)) .importValue true
      (.typeError,host) ∧
    Checked marked hooks host .undef (.primitive (.text c)) (.primitive (.text d)) .importValue true
      (.typeError,host)

theorem scenario_iff {s : Scenario} : s.ok = true ↔ Scenario.Evidence s := by
  cases s with
  | bogus => exact ⟨fun _ => invalid _ _ _,fun _ => rfl⟩
  | nonString => exact ⟨fun _ => non_strings host rfl,fun _ => rfl⟩
  | badKey => rw [Scenario.ok,Scenario.Evidence,decide_eq_true_eq,export_iff]
  | specifier => rw [Scenario.ok,Scenario.Evidence,decide_eq_true_eq,exposure_iff]
  | newEval => rw [Scenario.ok,Scenario.Evidence,decide_eq_true_eq,not_constructor_iff,never_iff]
  | newImport =>
    rw [Scenario.ok,Scenario.Evidence,decide_eq_true_eq,not_constructor_iff]
    exact ⟨fun ok => ⟨ok,.newTarget,.newTarget⟩,fun ok => ok.1⟩

structure Program where
  kind : Text
  behavior : Scenario
  deriving Repr, Lean.ToExpr

def approved (helper : Bool) (p : Program) :=
  decide (helper = p.behavior.helper ∧ p.kind = ascii "function") && p.behavior.ok

def Observed (helper : Bool) (p : Program) :=
  (helper = p.behavior.helper ∧ p.kind = ascii "function") ∧
  p.behavior.method.site.callable = true ∧ ShadowBase.Born realm fresh initial ∧
  (∀ call, Get call initial fresh (varKey p.behavior.method.name) receiver 2
    (.normal (.object p.behavior.method.site.id),initial)) ∧ p.behavior.Evidence

theorem approved_iff : approved helper p = true ↔ Observed helper p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,scenario_iff]
  have callable : p.behavior.method.site.callable = true := by cases p.behavior.method <;> rfl
  exact ⟨fun ok => ⟨ok.1,callable,ShadowBase.created _,inherited _,ok.2⟩,
    fun ok => ⟨ok.1,ok.2.2.2.2⟩⟩

end JsProof.Test262.ShadowGate
