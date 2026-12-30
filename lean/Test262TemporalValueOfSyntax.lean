import Test262TemporalTypesError
import ObjectTemporalStrings
import ObjectTemporalDurationParse

/-!
Resolve both constructor literals and static from calls. The check uses
the lexical binding for strict equality. Execution below justifies this
optimization using fresh object identities, even for identical payloads.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalValueOf
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalInvalid (Realm Ready)
open TemporalLex (Reader take word string endTest arrow)

inductive Source where
  | newObject (args : Input)
  | fromText (family : Family) (s : Text)
  deriving Lean.ToExpr

def Source.owner : Source → Family
  | .newObject a => a.family
  | .fromText f _ => f

def Source.read : Source → Option Payload
  | .newObject a => a.evaluate
  | .fromText .duration s => (DurationLiteral.parse s).map Payload.duration
  | .fromText f s => (ISO.convert f s).map ISO.Reading.payload

inductive Converted : Source → Payload → Prop where
  | construct {a v} : Input.Valid a v → Converted (.newObject a) v
  | duration {s d} : DurationLiteral.Parsed s d → Converted (.fromText .duration s) (.duration d)
  | iso {s v f} : ISO.Parsed f s v → Converted (.fromText f s) v.payload

theorem Source.converted {a : Source} {v} (ok : a.read = some v) : Converted a v := by
  cases a with
  | newObject args => exact .construct (TemporalConstruct.valid ok)
  | fromText f s =>
    by_cases dur : f = .duration
    · subst f
      change (DurationLiteral.parse s).map Payload.duration = some v at ok
      cases parse : DurationLiteral.parse s with
      | none => rw [parse] at ok; cases ok
      | some d =>
        rw [parse] at ok
        cases ok
        exact .duration (DurationLiteral.parsed parse)
    · have parse : (ISO.convert f s).map ISO.Reading.payload = some v := by
        cases f <;> first | exact ok | exact False.elim (dur rfl)
      cases found : ISO.convert f s with
      | none => rw [found] at parse; cases parse
      | some z =>
        rw [found] at parse
        cases parse
        exact .iso (ISO.parsed found)

structure Binding where
  name : String
  src : Source
  deriving Lean.ToExpr

inductive Relation where
  | lt | le | gt | ge
  deriving Lean.ToExpr

inductive Probe where
  | explicit (self : String)
  | order (op : Relation) (lhs rhs : String)
  | equal (negated : Bool) (lhs rhs : String) (expected : Bool)
  deriving Lean.ToExpr

structure Program where
  family : Family
  bindings : List Binding
  probes : List Probe
  deriving Lean.ToExpr

abbrev Names := List String
abbrev Env := String → ObjectId
def site (f : Family) : TemporalInvalid.Site := ⟨f,.fromString⟩

def named (a : String) : Names → Bool
  | [] => false
  | x::xs => if a = x then true else named a xs

theorem named_iff {a : String} {xs : Names} : named a xs = true ↔ a ∈ xs := by
  induction xs with
  | nil => simp [named]
  | cons x xs ih =>
    rw [named,List.mem_cons]
    split
    · rename_i eq
      exact ⟨fun _ => .inl eq,fun _ => rfl⟩
    · rename_i diff
      exact ⟨fun h => .inr (ih.mp h),fun h => ih.mpr (h.resolve_left diff)⟩

def accepts (f : Family) (ns : Names) (b : Binding) : Bool :=
  decide (named b.name ns = false ∧ b.src.owner = f) && match b.src.read with
  | some v => decide (v.family = f ∧ v.valid = true)
  | none => false

def prepare (f : Family) : Names → List Binding → Option Names
  | ns,[] => some ns
  | ns,b::bs => if accepts f ns b then prepare f (b.name::ns) bs else none

def Probe.test (ns : Names) : Probe → Bool
  | .explicit x => named x ns
  | .order _ x y => decide (named x ns = true ∧ named y ns = true)
  | .equal neg x y expected => decide (named x ns = true ∧ named y ns = true ∧ (decide (x = y) != neg) = expected)

def check (p : Program) : Bool :=
  match prepare p.family [] p.bindings with
  | none => false
  | some ns => p.probes.all (Probe.test ns)

end JsProof.Test262.TemporalValueOf
