import ObjectGlobalVar
import Test262ArrayHiddenIndexRead

/-! Global var instantiation precedes execution of the textual
definition on Object.prototype. The initializer is therefore an
update to a writable own data property even though the inherited
property has been locked in the meantime. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GlobalLockedShadow
open Objects Values
open Objects.Properties (defineProperty Field)
open EnumerateOwnFlag (fresh standard hooks dispatch dispatched CallsQuery)
open Arrays.Barrier (value)
open ArrayLengthRestore (Memory)
open TopLevel (varProperty)

structure Program where
  name : String
  inherited : Nat
  assigned : Nat
  expected : Nat
  deriving Repr, Lean.ToExpr

def Program.key (p : Program) := Key.string (Assignments.ascii p.name)

def attributes (n : Nat) : Object :=
  let off := Descriptor.fresh (.primitive (.flag false))
  let a := fresh.put Field.value.key (.fresh (value n))
  ((a.put Field.writable.key off).put Field.enumerable.key off).put Field.configurable.key off

def Program.initial (p : Program) : Memory :=
  ⟨[standard,fresh,attributes p.inherited,{},{},{}],()⟩

def locked (n : Nat) := Descriptor.data (value n) false false false

def observe (p : Program) : Option Bool := do
  let h ← GlobalVar.introduce 1 p.initial p.key
  let (.normal (.object 0),t) ← defineProperty .object hooks h 3 (.object 0) p.key (.object 2) | none
  let proto ← t.node 0
  guard (decide (proto.own p.key = some (locked p.inherited)))
  let z ← GlobalVar.place 1 t p.key (value p.assigned)
  let o ← dispatch z 1 .owns
  return decide (o.prototype = some 0) &&
    decide (o.own p.key = some (varProperty (value p.expected))) &&
    decide (z.node 0 = some proto)

def check (p : Program) := decide (observe p = some true)

def Verified (p : Program) : Prop :=
  ∀ strict, ∃ h t z proto o,
    (TopLevel.Goal.script strict).thisValue 1 = .object 1 ∧
    GlobalVar.Introduced 1 strict p.initial p.key h ∧
    defineProperty .object hooks h 3 (.object 0) p.key (.object 2) =
      some (.normal (.object 0),t) ∧
    t.node 0 = some proto ∧ proto.own p.key = some (locked p.inherited) ∧
    GlobalVar.Placed 1 hooks.call strict t p.key (value p.assigned) z ∧
    CallsQuery z 1 .owns o ∧ o.prototype = some 0 ∧
    o.own p.key = some (varProperty (value p.expected)) ∧ z.node 0 = some proto ∧
    Get hooks.call z 1 p.key (.object 1) 1 (.normal (value p.expected),z)

theorem verified {p} (ok : check p = true) : Verified p := by
  intro strict
  have result : observe p = some true := of_decide_eq_true ok
  unfold observe at result
  obtain ⟨h,declared,step⟩ := Assign.bind_some_iff.mp result
  obtain ⟨⟨v,t⟩,defined,step⟩ := Assign.bind_some_iff.mp step
  cases v with
  | normal a =>
    cases a with
    | object i =>
      cases i with
      | zero =>
        obtain ⟨proto,hit,step⟩ := Assign.bind_some_iff.mp step
        obtain ⟨lock,step⟩ := DescriptorScripts.guard_then.mp step
        obtain ⟨z,placed,step⟩ := Assign.bind_some_iff.mp step
        obtain ⟨o,lookup,done⟩ := Assign.bind_some_iff.mp step
        obtain ⟨props,same⟩ := Bool.and_eq_true_iff.mp (Option.some.inj done)
        obtain ⟨parent,own⟩ := Bool.and_eq_true_iff.mp props
        have reads := dispatched lookup
        have slot : o.own p.key = some (varProperty (value p.expected)) := of_decide_eq_true own
        exact ⟨h,t,z,proto,o,rfl,GlobalVar.introduced declared strict,defined,hit,
          of_decide_eq_true lock,GlobalVar.placed hooks.call placed strict,reads,
          of_decide_eq_true parent,slot,of_decide_eq_true same,⟨_,.own reads.2 slot,.data⟩⟩
      | succ => cases step
    | _ => cases step
  | _ => cases step

end JsProof.Test262.GlobalLockedShadow
