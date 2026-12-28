import Test262WeakTargetConstruct

/-!
Public observations and hidden slot allocations remain separate.
A successful reflective invocation installs slots. An exception
bypasses that step and leaves the accessor's resulting public heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World functionObject)
open WeakLife (Brand Operand proto eval)
open Weak (Action Frame)
open KeyedTable (verifyRead)

def Expected.ctor : Expected → ObjectId
  | .object => ObjectBox.Brand.ordinary.ctor
  | .array => ObjectBox.Brand.array.ctor
  | .intrinsic b => WeakLife.ctor b

def Expected.id : Expected → ObjectId
  | .object => ObjectBox.Brand.ordinary.prototype
  | .array => ObjectBox.Brand.array.prototype
  | .intrinsic b => proto b

def inspect (s : State) (x : String) (e : Expected) : Option State := do
  let i ← KeyedTable.bound s.user x
  let (.normal answer,t) ← Lineage.objectGet ObjectBox.realm s.user.heap (.object i) | none
  verifyRead t e.ctor protoKey (.object e.id)
  guard (decide (answer = .object e.id))
  return {s with user := {s.user with heap := t}}

def Inspected (s : State) (x : String) (e : Expected) (z : State) :=
  ∃ i o, ObjectBox.lookup s.user.heap x = some (.object i) ∧
    s.user.heap.node i = some o ∧ o.prototype = some e.id ∧
    ClassBoxed.Data s.user.heap e.ctor protoKey (.object e.id) ∧ z = s

def counted (s : State) (x : String) (n : Nat) : Option State := do
  let v ← ObjectBox.lookup s.user.heap x
  guard (decide (v = num n))
  return s

def direct (s : State) : Command → Option State
  | .setProto x p => setProto s x p
  | .bind x g => define s x g
  | .raises r => abrupt s r
  | .protoIs x e => inspect s x e
  | .count x n => counted s x n
  | .create .. => none

def Direct (s z : State) : Command → Prop
  | .setProto x p => Updated s x p z
  | .bind x g => Defined s x g z
  | .raises r => Abrupt s r z
  | .protoIs x e => Inspected s x e z
  | .count x n => ObjectBox.lookup s.user.heap x = some (num n) ∧ z = s
  | .create .. => False

def noop : Frame := ⟨.pure (.normal .undef),WeakLife.normal⟩

def plan (s : State) (c : Command) : Option (Frame × State) := do
  if let .create x r := c then return ← create s x r
  return (noop,← direct s c)

inductive Planned (s : State) : Command → Frame → State → Prop
  | created {x r f z} : Created s x r f z → Planned s (.create x r) f z
  | direct {c z} : Direct s z c → Planned s c noop z

variable {s z : State} {f : Frame} {c : Command} {x : String} {e : Expected}

theorem inspected (ok : inspect s x e = some z) : Inspected s x e z := by
  obtain ⟨i,known,more⟩ := unpack ok
  obtain ⟨⟨out,_⟩,hit,more⟩ := unpack more
  cases out with
  | normal answer =>
    obtain ⟨⟨⟩,read,more⟩ := unpack more
    obtain ⟨_,same,done⟩ := unpack more
    cases of_decide_eq_true (guarded same)
    cases done
    rw [Lineage.object_agrees] at hit
    obtain ⟨o,node,eq⟩ := Lineage.direct_iff.mp hit
    cases p : o.prototype with
    | none => rw [p] at eq;cases eq
    | some =>
      rw [p] at eq
      cases eq
      exact ⟨i,o,WeakLife.known known,node,p,KeyedTable.verify_iff.mp read,rfl⟩
  | _ => cases more

theorem observed (ok : direct s c = some z) : Direct s z c := by
  cases c with
  | setProto => exact updated ok
  | bind => exact defined ok
  | create => cases ok
  | raises => exact caught ok
  | protoIs => exact inspected ok
  | count =>
    obtain ⟨_,hit,more⟩ := unpack ok
    obtain ⟨_,value,done⟩ := unpack more
    cases of_decide_eq_true (guarded value)
    cases done
    exact ⟨hit,rfl⟩

theorem planned (ok : plan s c = some (f,z)) : Planned s c f z := by
  cases c with
  | create => exact .created (created ok)
  | _ =>
    obtain ⟨_,hit,done⟩ := unpack ok
    cases done
    exact .direct (observed hit)
end JsProof.Test262.WeakTarget
