import Test262AsyncDisposeRun
import Test262AsyncDisposeRead
import Test262GeneratorMetaObserve

/-!
The declaration chain comes from the generator, not its iterator.
Probe the own data property in the property-helper model. The absent
method path checks the returned native promise with OrdinaryHasInstance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncDispose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open GeneratorMeta (Probe ascii)
open ArrayCallback (argumentRecord argument_length indexValue)

def owner : Option Text → Nat
  | none => shared
  | some _ => disposeFn

def field : Option Text → Key
  | none => token
  | some name => .string name

def graph : GeneratorMeta.World :=
  {helpers:=.property,heap:=realm true,slots:=[(shared,.plain),(disposeFn,.builtIn)]}

def member (h : World) (i : Nat) : Option Bool := do
  let .object proto ← getValue h promiseCtor (key "prototype") | none
  Lineage.contains h i proto

def Member (h : World) (i : Nat) :=
  ∃ proto, Found h promiseCtor (key "prototype") (.object proto) ∧
    Lineage.contains h i proto = some true

theorem member_true {h i} (yes : member h i = some true) : Member h i := by
  obtain ⟨v,got,inside⟩ := unpack yes
  cases v with
  | object => exact ⟨_,found got,inside⟩
  | _ => cases inside

def instanceCheck : Option Unit := do
  let (c,t) ← launch .absent empty
  guard (synchronous .absent c t)
  guard (decide (member t c.address = some true))

def InstanceCheck :=
  ∃ c t, Launched .absent empty c t ∧ synchronous .absent c t = true ∧
    Member t c.address

theorem instance_checked (ok : instanceCheck = some ()) : InstanceCheck := by
  obtain ⟨⟨c,t⟩,made,rest⟩ := unpack ok
  obtain ⟨_,sync,found⟩ := unpack rest
  exact ⟨_,_,launch_iff.mp made,guarded sync,member_true (of_decide_eq_true (guarded found))⟩

def typeName (fn : Nat) :=
  if (graph.role fn).callable then ascii "function" else ascii "object"

def check : Program → Bool
  | .typeOf expected => decide (typeName disposeFn = expected)
  | .instance => instanceCheck.isSome
  | .probe k q => (q.run graph (owner k) (field k)).isSome
  | .call p vals => (run p (vals.map Objects.Value.primitive)).isSome

def Checked : Program → Prop
  | .typeOf expected => typeName disposeFn = expected
  | .instance => InstanceCheck
  | .probe k q => ∃ d t, GeneratorMeta.Probed graph (owner k) (field k) q d t
  | .call p vals => ∃ t, Ran p (vals.map Objects.Value.primitive) t

theorem checked {cmd : Program} (yes : check cmd = true) : Checked cmd := by
  cases cmd with
  | typeOf d => rw [Checked];exact of_decide_eq_true yes
  | «instance» =>
    cases eq : instanceCheck with
    | none => rw [check,eq] at yes;cases yes
    | some u => cases u;exact instance_checked eq
  | probe k q =>
    rw [Checked]
    cases eq : q.run graph (owner k) (field k) with
    | none => rw [check,eq] at yes;cases yes
    | some result => cases result;exact ⟨_,_,GeneratorMeta.probed eq⟩
  | call p vals =>
    rw [Checked]
    cases eq : run p (vals.map Objects.Value.primitive) with
    | none => rw [check,eq] at yes;cases yes
    | some t => exact ⟨_,ran eq⟩

end JsProof.Test262.AsyncDispose
