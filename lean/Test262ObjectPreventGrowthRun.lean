import ObjectClosedDefinition
import Test262ArrayLengthRestoreRead

/-!
Prevent extensions on a fresh ordinary object before allocating the
descriptor. Both public operations reject without installing a key.
The observed own-property query runs after that exact rejection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectPreventGrowth
open Objects Values
open Objects.Properties (Method defineProperty)
open EnumerateOwnFlag (standard fresh hooks Attr dispatch CallsQuery dispatched)
open ArrayLengthRestore (Memory)

structure Program where
  method : Method
  name : Text
  n : Nat
  expected : Bool
  deriving Repr, Lean.ToExpr

def start : Memory := ⟨[standard,fresh,{},{},{},{}],()⟩
def closed := start.setNode 1 (Integrity.close fresh)
def attributes (n : Nat) := (Attr.value n).literal
def ready (n : Nat) := (closed.allocate (attributes n)).2
def Program.key (p : Program) := Key.string p.name

def observe (p : Program) : Option Bool := do
  let (.normal (.object 1),h) ← Integrity.Mutation.run Integrity.ordinary start 1 .prevent | none
  let (i,t) := h.allocate (attributes p.n)
  let (result,z) ← defineProperty p.method hooks t 3 (.object 1) p.key (.object i)
  guard (decide (result = p.method.result 1 false))
  let o ← dispatch z 1 .owns
  return (o.own p.key).isSome

theorem prevented :
    Integrity.Mutation.run Integrity.ordinary start 1 .prevent = some (.normal (.object 1),closed) :=
  Objects.Properties.ClosedDefinition.prevent (o:=fresh) rfl

theorem rejected (p : Program) :
    defineProperty p.method hooks (ready p.n) 3 (.object 1) p.key (.object 6) =
      some (p.method.result 1 false,ready p.n) :=
  Objects.Properties.ClosedDefinition.after
    (d:={value:=some (Arrays.Barrier.value p.n)}) (t:=ready p.n) rfl
    (o:=Integrity.close fresh) rfl rfl rfl p.method

def check (p : Program) := decide (observe p = some p.expected)

def Verified (p : Program) : Prop :=
  Integrity.Mutation.run Integrity.ordinary start 1 .prevent = some (.normal (.object 1),closed) ∧
    closed.allocate (attributes p.n) = (6,ready p.n) ∧
    defineProperty p.method hooks (ready p.n) 3 (.object 1) p.key (.object 6) =
      some (p.method.result 1 false,ready p.n) ∧
    CallsQuery (ready p.n) 1 .owns (Integrity.close fresh) ∧
    (Integrity.close fresh).own p.key = none ∧ p.expected = false

theorem verified {p} (ok : check p = true) : Verified p := by
  have ran : observe p = some p.expected := of_decide_eq_true ok
  unfold observe at ran
  rw [prevented] at ran
  obtain ⟨_,h,step⟩ := Assign.bind_some_iff.mp ran
  cases h
  obtain ⟨⟨v,z⟩,result,next⟩ := Assign.bind_some_iff.mp step
  change defineProperty p.method hooks (ready p.n) 3 (.object 1) p.key (.object 6) = _ at result
  rw [rejected] at result
  cases result
  obtain ⟨_,tail⟩ := DescriptorScripts.guard_then.mp next
  obtain ⟨o,lookup,done⟩ := Assign.bind_some_iff.mp tail
  have read : CallsQuery (ready p.n) 1 .owns o := dispatched lookup
  have eq : o = Integrity.close fresh :=
    Option.some.inj (read.2.symm.trans rfl)
  subst o
  exact ⟨prevented,rfl,rejected p,read,rfl,(Option.some.inj done).symm⟩

end JsProof.Test262.ObjectPreventGrowth
