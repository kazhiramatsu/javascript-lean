import Test262IteratorSurfaceRealm

/-! Reflect.getOwnPropertyDescriptor on a projected intrinsic
materializes an ordinary descriptor object. A read on that fresh
object is distinct from a direct property read on the intrinsic. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorSurface
open Objects
open Values (Datum Text)
open BoundInvocation (key)
open IteratorTrace (Memory root)
open IteratorPlan (iterCtor iterProto)
open IteratorShape (Entry)
open DescriptorScripts (V)

inductive Target where
  | global | ctor | prototype | member (e : Entry)
  deriving Repr, Lean.ToExpr

def Target.id : Target → ObjectId
  | .global => globalId
  | .ctor => iterCtor
  | .prototype => iterProto
  | .member e => e.id

def Resolved (t : Target) : Prop :=
  match t with
  | .global => ∀ strict, (TopLevel.Goal.script strict).thisValue globalId = .object t.id
  | .ctor => Read globalId (key "Iterator") (.object t.id)
  | .prototype => Read iterCtor (key "prototype") (.object t.id)
  | .member e => Read e.path (key e.name) (.object t.id)

theorem resolved (t : Target) : Resolved t := by
  cases t with
  | global => exact roots.1
  | ctor => exact roots.2.1
  | prototype => exact roots.2.2.1
  | member e => exact (method_link e).1

def callable (i : ObjectId) : Bool :=
  i == iterCtor || i == IteratorShape.fromId || IteratorPlan.methods.any (fun m => i == m.id)

theorem callable_entries (e : Entry) : callable e.id = true := by
  cases e with
  | fromFn => rfl
  | prototype m => cases m <;> rfl

def kind : V → V
  | .object i => .primitive (.text (Assignments.ascii
      (if callable i then "function" else "object")))
  | .symbol _ => .primitive (.text (Assignments.ascii "symbol"))
  | .primitive d => .primitive (.text (Assignments.ascii
    (match d with
    | .undef => "undefined" | .null => "object" | .number _ => "number"
    | .text _ => "string" | .flag _ => "boolean" | .big _ => "bigint")))

def lookup (h : Memory) (i : ObjectId) (k : Key) : Option V := do
  let o ← h.node i
  let .data v _ _ _ ← o.own k | none
  return v

theorem looked {h i k v} (ok : lookup h i k = some v) :
    Get inert h i k (.object i) 1 (.normal v,h) := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨d,own,done⟩ := Assign.bind_some_iff.mp rest
  cases d with
  | accessor => cases done
  | data => cases done; exact ⟨_,.own node own,.data⟩

structure Claim where
  field : String
  typeof : Bool
  expected : Option Datum
  deriving Repr, Lean.ToExpr

def Claim.goal (c : Claim) : V :=
  match c.expected with
  | some d => .primitive d
  | none => .object iterCtor

def Claim.observation (c : Claim) (v : V) := if c.typeof then kind v else v

def probe (h : Memory) (i : ObjectId) (c : Claim) : Bool :=
  (lookup h i (key c.field)).any fun v => Properties.same (c.observation v) c.goal

def Observed (h : Memory) (i : ObjectId) (c : Claim) :=
  ∃ v, Get inert h i (key c.field) (.object i) 1 (.normal v,h) ∧ c.observation v = c.goal

theorem observation {h i c} (ok : probe h i c = true) : Observed h i c := by
  unfold probe at ok
  cases got : lookup h i (key c.field) with
  | none => rw [got] at ok; cases ok
  | some v =>
    rw [got] at ok
    exact ⟨v,looked got,(Properties.same_iff _ _).mp ok⟩

theorem observations {h i cs} (ok : List.all cs (probe h i) = true) :
    ∀ c ∈ cs, Observed h i c := by
  induction cs with
  | nil => intro _ m; cases m
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro y member
    cases member with
    | head => exact observation first
    | tail _ m => exact ih rest y m

def descriptor (d : Descriptor) : Object :=
  {DescriptorScripts.attributes d with prototype := some root}

def test (t : Target) (name : Text) (cs : List Claim) : Bool :=
  match (intrinsic.node t.id).bind (fun o => o.own (.string name)) with
  | none => false
  | some d =>
    let (i,h) := intrinsic.allocate (descriptor d)
    cs.all (probe h i)

def Checked (t : Target) (name : Text) (cs : List Claim) : Prop :=
  Resolved t ∧ ∃ o d i h, intrinsic.node t.id = some o ∧ o.own (.string name) = some d ∧
    intrinsic.allocate (descriptor d) = (i,h) ∧ intrinsic.node i = none ∧
    h.node i = some (descriptor d) ∧ ∀ c ∈ cs, Observed h i c

theorem checked {t name cs} (ok : test t name cs = true) : Checked t name cs := by
  unfold test at ok
  split at ok
  · cases ok
  · next d got =>
    obtain ⟨o,node,own⟩ := Assign.bind_some_iff.mp got
    exact ⟨resolved _,o,d,_,_,node,own,rfl,Heap.allocate_fresh intrinsic (descriptor d),
      Heap.node_allocate intrinsic (descriptor d),
      observations ok⟩

end JsProof.Test262.IteratorSurface
