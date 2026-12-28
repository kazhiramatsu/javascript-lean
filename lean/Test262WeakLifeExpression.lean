import Test262WeakLifeInvoke

/-!
Ordinary expressions produce an explicit slot action and a new
public state. A call's reply is used only by its observation frame.
No fabricated normal or exceptional completion is used for failure
to obtain a binding or to decode an operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakLife
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (State Leaf value bound verifyRead)
open Weak (Method Frame Action Reply)

def pureValue (v : V) := Action.pure (.normal v)

def typeName (s : State) (id : ObjectId) :=
  str (if callable s (.object id) then "function" else "object")

def expression (s : State) : Expr → Option (Action × State)
  | .plain p => do
    let (v,t) ← eval s p
    return (pureValue v,t)
  | .construct b new arg => do
    let (v,t) ← eval s arg
    init t b new v
  | .invoke r args => invoke s r args
  | .typeOf p => do
    let (.object i,t) ← eval s p | none
    return (pureValue (typeName t i),t)
  | .extensible x => do
    let id ← bound s x
    let o ← s.heap.node id
    return (pureValue (flag o.extensible),s)
  | .instanceOf x b => do
    let id ← bound s x
    readProto s b
    let answer ← Lineage.contains s.heap id (proto b)
    return (pureValue (flag answer),s)

def Expression (s : State) (a : Action) (t : State) : Expr → Prop
  | .plain p => ∃ v, Evaluated s v t p ∧ a = pureValue v
  | .construct b new arg => ∃ v u, Evaluated s v u arg ∧ Initialized u b new v a t
  | .invoke r args => Invoked s r args a t
  | .typeOf p => ∃ i, Evaluated s (.object i) t p ∧ a = pureValue (typeName t i)
  | .extensible x => ∃ i o, ObjectBox.lookup s.heap x = some (.object i) ∧
      s.heap.node i = some o ∧ a = pureValue (flag o.extensible) ∧ t = s
  | .instanceOf x b => ∃ i answer, ObjectBox.lookup s.heap x = some (.object i) ∧
      Proto s b ∧ (answer = true ↔ Reach s.heap i (proto b)) ∧ a = pureValue (flag answer) ∧ t = s

theorem interpreted {s a e t} (ok : expression s e = some (a,t)) : Expression s a t e := by
  cases e with
  | plain =>
    obtain ⟨⟨_,_⟩,actual,done⟩ := unpack ok
    cases done
    exact ⟨_,evaluated actual,rfl⟩
  | construct =>
    obtain ⟨⟨_,_⟩,actual,rest⟩ := unpack ok
    exact ⟨_,_,evaluated actual,initialized rest⟩
  | invoke => exact invoked ok
  | typeOf =>
    obtain ⟨⟨v,_⟩,actual,done⟩ := unpack ok
    cases v with
    | object =>
      cases done
      exact ⟨_,evaluated actual,rfl⟩
    | _ => cases done
  | extensible =>
    obtain ⟨_,found,more⟩ := unpack ok
    obtain ⟨_,node,done⟩ := unpack more
    cases done
    exact ⟨_,_,known found,node,rfl,rfl⟩
  | instanceOf =>
    obtain ⟨_,found,more⟩ := unpack ok
    obtain ⟨⟨⟩,read,more⟩ := unpack more
    obtain ⟨_,answer,done⟩ := unpack more
    cases done
    exact ⟨_,_,known found,KeyedTable.verify_iff.mp read,Lineage.contains_iff answer,rfl,rfl⟩
end JsProof.Test262.WeakLife
