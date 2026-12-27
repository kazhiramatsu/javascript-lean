import Test262RegexpFlagSite
import Test262StringFlagsLookup

/-! The pre-helper assertions can inspect the ordinary descriptor
snapshot and the function at its get field. Neither operation invokes
the getter itself. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegexpFlagProperty
open Objects
open Values (Datum)
open IntrinsicOwn (Part Reads)

inductive Field where
  | setter
  | getterType
  | configurable
  | enumerable
  | metadata (k : Meta)
  deriving Repr, Lean.ToExpr

structure Probe where
  field : Field
  value : Datum
  deriving Repr, Lean.ToExpr

def Field.actual (s : Site) : Field → Datum
  | .setter => .undef
  | .getterType => .text (Assignments.ascii (SymbolRegistryScript.V.fn s.fn).typeOf)
  | .configurable => .flag true
  | .enumerable => .flag false
  | .metadata k => k.value s

def Probe.check (s : Site) (p : Probe) := Harness.same (p.field.actual s) p.value

def Probe.Holds (s : Site) (p : Probe) : Prop :=
  match p.field with
  | .setter => Reads s.result s.recordId Part.setter.key (.primitive p.value)
  | .configurable => Reads s.result s.recordId Part.configurable.key (.primitive p.value)
  | .enumerable => Reads s.result s.recordId Part.enumerable.key (.primitive p.value)
  | .getterType => Reads s.result s.recordId Part.getter.key (.object s.fn) ∧
      s.result.node s.fn = some s.function ∧
      StringFlags.callable StringFlags.initial.heap (.object s.fn) = true ∧
      p.value = Datum.text (Assignments.ascii "function")
  | .metadata k => Reads s.result s.recordId Part.getter.key (.object s.fn) ∧
      Reads s.result s.fn k.key (.primitive p.value)

theorem callable (s : Site) :
    StringFlags.callable StringFlags.initial.heap (.object s.fn) = true := by
  cases s with
  | flags => rfl
  | flag f => cases f <;> rfl

theorem probe (s : Site) (p : Probe) (hit : p.check s = true) : p.Holds s := by
  obtain ⟨field,v⟩ := p
  have eq : field.actual s = v := (Harness.same_iff _ _).mp hit
  subst v
  cases field with
  | setter => exact (query s).2.read (f:=.setter) rfl
  | configurable => exact (query s).2.read (f:=.configurable) rfl
  | enumerable => exact (query s).2.read (f:=.enumerable) rfl
  | getterType => exact ⟨getter s,function s,callable s,rfl⟩
  | metadata k => exact ⟨getter s,IntrinsicOwn.reads (function s) (data s k)⟩

def Snapshot (s : Site) :=
  IntrinsicOwn.getOwnDescriptor s.initial StringFlags.prototype 0 s.key =
    some (.normal (.object s.recordId),s.result) ∧
  IntrinsicOwn.Fresh s.initial s.result 0 s.recordId s.descriptor ∧
  Reads s.result s.recordId Part.getter.key (.object s.fn)

theorem snapshot (s : Site) : Snapshot s := ⟨(query s).1,(query s).2,getter s⟩

def Before (s : Site) (xs : List Probe) :=
  Snapshot s ∧ BigIntMethod.Visits (Probe.Holds s) xs

theorem before {xs : List Probe} (s : Site) (hit : xs.all (Probe.check s) = true) : Before s xs :=
  ⟨snapshot s,BigIntMethod.all (probe s) hit⟩

end JsProof.Test262.RegexpFlagProperty
