import Test262FunctionDescriptorBuild
import Test262DescriptorCopies

/-! Closed observation: inspect a fresh copy's value or descriptor
flags, or establish absence directly at the function. The prototype
chain cannot provide a missing own property. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionDescriptor
open Objects Values
open Objects.Properties (Field)
open EnumerateOwnFlag (dispatch CallsQuery dispatched)
open DescriptorCopies (save Saved save_iff field)

inductive Query where
  | absent
  | value (v : Text)
  | flags (writable enumerable configurable getter setter : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  source : Source
  key : Text
  query : Query
  deriving Repr, Lean.ToExpr

def flag (o : Object) (f : Field) (b : Bool) : Bool :=
  decide (field o f = some (.primitive (.flag b)))

def assertions (o : Object) : Query → Bool
  | .absent => false
  | .value v => decide (field o .value = some (.primitive (.text v)))
  | .flags w e c g s =>
    flag o .writable w && flag o .enumerable e && flag o .configurable c &&
      decide ((o.own Field.getter.key).isSome = g) && decide ((o.own Field.setter.key).isSome = s)

def inspect (p : Program) (t : Heap Unit) : Option Bool := do
  let i := p.source.pair.1
  let o ← t.node i
  match o.own (.string p.key) with
  | none => return match p.query with | .absent => true | _ => false
  | some _ =>
    let a ← save t i (.string p.key)
    let desc ← dispatch a.heap a.id .owns
    return assertions desc p.query

def run (p : Program) : Option Bool := do
  let t ← init p.source
  inspect p t

def check (dynamic : Bool) (p : Program) :=
  decide (p.source.dynamic = dynamic) && decide (run p = some true)

def Inspected (p : Program) (t : Heap Unit) : Prop :=
  let i := p.source.pair.1
  (∃ o, t.node i = some o ∧ o.own (.string p.key) = none ∧ p.query = .absent) ∨
  (∃ a desc, Saved t i (.string p.key) a ∧ CallsQuery a.heap a.id .owns desc ∧
    desc = DescriptorScripts.attributes a.source ∧ assertions desc p.query = true)

theorem inspected {p t} (ok : inspect p t = some true) : Inspected p t := by
  unfold inspect at ok
  obtain ⟨o,hit,done⟩ := Assign.bind_some_iff.mp ok
  cases own : o.own (.string p.key) with
  | none =>
    left
    refine ⟨o,hit,own,?_⟩
    rw [own] at done
    cases q : p.query with
    | absent => rfl
    | _ => rw [q] at done; cases done
  | some d =>
    right
    rw [own] at done
    obtain ⟨a,copy,read⟩ := Assign.bind_some_iff.mp done
    obtain ⟨desc,lookup,checked⟩ := Assign.bind_some_iff.mp read
    have method := dispatched lookup
    have saved := save_iff.mp copy
    refine ⟨a,desc,saved,method,?_,Option.some.inj checked⟩
    obtain ⟨_,_,_,_,_,stored,_⟩ := saved
    exact Option.some.inj (method.2.symm.trans stored)

def Verified (dynamic : Bool) (p : Program) : Prop :=
  p.source.dynamic = dynamic ∧ Allocated p.source ∧
    ∃ t, Entered p.source t ∧ Inspected p t

theorem verified {dynamic p} (ok : check dynamic p = true) : Verified dynamic p := by
  obtain ⟨mode,ready⟩ := Bool.and_eq_true_iff.mp ok
  have done : run p = some true := of_decide_eq_true ready
  unfold run at done
  obtain ⟨t,start,finish⟩ := Assign.bind_some_iff.mp done
  exact ⟨of_decide_eq_true mode,allocated p.source,t,entered start,inspected finish⟩

theorem ordinary_only {p} (v : Verified false p) : p.source ≠ .constructor := by
  intro dynamic
  have mode := v.1
  rw [dynamic] at mode
  cases mode

end JsProof.Test262.FunctionDescriptor
