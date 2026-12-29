import ObjectDescriptorPrefix
import ObjectGlobalVarWrite
import Test262ObjectPrototypeCallRealm
import Test262ArrayHiddenIndexRead

/-!
Create and initialize three fresh global var properties, then append
an enumerable configurable getter. The projected global keeps all
eight ordinary function bindings of the two default harness files.
Their bodies cannot run while converting a function object to a
descriptor. All six descriptor fields are absent from each function.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.GlobalBagFailure
open Objects Values
open ObjectPrototypeCall (Store key world)
open Objects.Properties (Field defineProperty)
open EnumerateOwnFlag (fresh)
open TopLevel (varProperty)

structure Program where
  alias : String
  dest : String
  result : String
  added : Text
  expected : Bool
  deriving Repr, Lean.ToExpr

def Program.source (p : Program) := key p.alias
def Program.target (p : Program) := key p.dest
def Program.flag (p : Program) := key p.result
def Program.prop (p : Program) := Key.string p.added

def baseFunctions : List (String × Nat) :=
  [("isNegativeZero",11),("isPrimitive",12),("formatIdentityFreeValue",13),
   ("formatSimpleValue",14),("assert",15),("compareArray",16),("Test262Error",17),
   ("$DONOTEVALUATE",18)]

def emitted := baseFunctions.map fun (x,i) => (key x,varProperty (.object i))
def global : Object := {prototype := some 0, properties := emitted}

def attrs : Object :=
  let yes := Descriptor.fresh (.primitive (.flag true))
  let a := fresh.put Field.getter.key (.fresh (.object 9))
  (a.put Field.enumerable.key yes).put Field.configurable.key yes

def start : Store :=
  ⟨world.nodes ++ [global,fresh,fresh,attrs] ++ baseFunctions.map (fun _ => fresh),()⟩

def flag (b : Bool) := Objects.Value.primitive (.flag b)

def hooks : Objects.Properties.Hooks Unit := ⟨ArraySize.inert,fun _ i => i == 9⟩

def prepare (p : Program) : Option Store := do
  let h ← GlobalVar.introduce 7 start p.source
  let s ← GlobalVar.introduce 7 h p.target
  let u ← GlobalVar.introduce 7 s p.flag
  let v ← GlobalVar.place 7 u p.source (.object 7)
  let w ← GlobalVar.place 7 v p.target (.object 8)
  let y ← GlobalVar.place 7 w p.flag (flag false)
  let (.normal result,t) ← defineProperty .object hooks y 4 (.object 7) p.prop (.object 10) | none
  guard (decide (result = .object 7))
  return t

def Prepared (p : Program) (t : Store) : Prop :=
  ∀ strict, ∃ h s u v w y,
    (TopLevel.Goal.script strict).thisValue 7 = .object 7 ∧
    GlobalVar.Introduced 7 strict start p.source h ∧
    GlobalVar.Introduced 7 strict h p.target s ∧
    GlobalVar.Introduced 7 strict s p.flag u ∧
    GlobalVar.Placed 7 hooks.call strict u p.source (.object 7) v ∧
    GlobalVar.Placed 7 hooks.call strict v p.target (.object 8) w ∧
    GlobalVar.Placed 7 hooks.call strict w p.flag (flag false) y ∧
    defineProperty .object hooks y 4 (.object 7) p.prop (.object 10) = some (.normal (.object 7),t)

theorem prepared {p t} (ok : prepare p = some t) : Prepared p t := by
  intro strict
  unfold prepare at ok
  obtain ⟨h,a,step⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨s,b,step⟩ := Assign.bind_some_iff.mp step
  obtain ⟨u,c,step⟩ := Assign.bind_some_iff.mp step
  obtain ⟨v,d,step⟩ := Assign.bind_some_iff.mp step
  obtain ⟨w,e,step⟩ := Assign.bind_some_iff.mp step
  obtain ⟨y,f,step⟩ := Assign.bind_some_iff.mp step
  obtain ⟨⟨r,z⟩,defn,done⟩ := Assign.bind_some_iff.mp step
  cases r with
  | normal a' =>
    obtain ⟨target,last⟩ := DescriptorScripts.guard_then.mp done
    cases last
    rw [of_decide_eq_true target] at defn
    exact ⟨h,s,u,v,w,y,rfl,GlobalVar.introduced a strict,GlobalVar.introduced b strict,
      GlobalVar.introduced c strict,GlobalVar.placed hooks.call d strict,
      GlobalVar.placed hooks.call e strict,GlobalVar.placed hooks.call f strict,defn⟩
  | _ => cases done

end JsProof.Test262.GlobalBagFailure
