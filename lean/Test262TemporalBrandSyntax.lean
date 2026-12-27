import Test262TemporalConstruct
import ObjectArrayCreate

/-!
Receiver checks for captured functions. Distinguish the actual prototype
method from the function obtained from the "get" field of an accessor
descriptor. The choice of call or apply is determined by the declaration
of the argument array and checked at every invocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalBrand
open Objects Objects.Temporal
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key str num flag ascii)

structure Site where
  owner : Family
  property : String
  getter : Bool
  deriving Lean.ToExpr

def Site.admitted (s : Site) : Bool :=
  if s.getter then TemporalGetter.registered s.property (TemporalAPI.getters s.owner.name)
  else TemporalBuiltin.attached (TemporalAPI.methods s.owner.name)
    (TemporalBuiltin.holder s.owner.name true) s.property

def Site.Listed (s : Site) : Prop :=
  if s.getter then s.property ∈ TemporalAPI.getters s.owner.name
  else ∃ m, m ∈ TemporalAPI.methods s.owner.name ∧
    m.owner = ["Temporal",s.owner.name,"prototype"] ∧ m.key = s.property

theorem listed {s : Site} (ok : s.admitted = true) : s.Listed := by
  rw [Site.admitted] at ok
  rw [Site.Listed]
  cases g : s.getter with
  | true => rw [g] at ok; exact TemporalGetter.member ok
  | false => rw [g] at ok; exact TemporalBuiltin.selected ok

def Site.binding (s : Site) : String :=
  if s.property = "with" then "with_" else s.property

def Site.gate (s : Site) : Gate :=
  if !s.getter && decide (s.property = "valueOf") then .unconditional else .require s.owner

def Site.field (s : Site) (fn : ObjectId) : Descriptor :=
  if s.getter then TemporalGetter.field fn else .data (.object fn) true false true

inductive Argument where
  | text (v : Values.Text)
  | record (name : String) (x : Literal) (next : Option (String × Literal))
  | instanceValue (input : Input)
  deriving Lean.ToExpr

inductive Receiver where
  | scalar (v : Values.Datum)
  | symbol
  | plain
  | constructorObject
  | prototypeObject
  | instanceValue (input : Input)
  deriving Lean.ToExpr

def Argument.valid : Argument → Bool
  | .text _ => true
  | .record k v none => decide (k ≠ "__proto__") && v.safe
  | .record k v (some (q,x)) =>
      decide (k ≠ "__proto__" ∧ q ≠ "__proto__" ∧ k ≠ q) && v.safe && x.safe
  | .instanceValue p => p.evaluate.isSome

def unaccepted : Gate → Family → Bool
  | .unconditional,_ => true
  | .require f,other => decide (other ≠ f)

def Receiver.invalid (gate : Gate) : Receiver → Bool
  | .instanceValue p => p.evaluate.isSome && unaccepted gate p.family
  | _ => true

structure Program where
  site : Site
  argument : Option Argument
  receivers : List Receiver
  deriving Lean.ToExpr

def safe : Option Argument → Bool
  | none => true
  | some x => x.valid

def check (p : Program) : Bool :=
  p.site.admitted && safe p.argument && !p.receivers.isEmpty &&
    p.receivers.all (Receiver.invalid p.site.gate)

end JsProof.Test262.TemporalBrand
