import Test262WeakLifeConstruct

/-!
Method lookup, dynamic this and argument order. A detached call
looks up call on the actual function before evaluating the explicit
receiver. Slot checks use that receiver even for ordinary objects
with properties that happen to spell slot names.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakLife
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (State Leaf value bound verifyRead)
open Weak (Method Frame Action Reply)

def resolve (s : State) : Receiver → Option (Method × V × State)
  | .direct name m => do
    let id ← bound s name
    methodRead s id m
    return (m,.object id,s)
  | .borrowed name receiver => do
    let id ← bound s name
    let m ← identify id
    verifyRead s.heap id (key "call") (.object KeyedTable.callId)
    let (v,t) ← eval s receiver
    return (m,v,t)

def Resolved (s : State) (m : Method) (thisArg : V) (t : State) : Receiver → Prop
  | .direct name sub =>
    ∃ i, ObjectBox.lookup s.heap name = some (.object i) ∧ MethodRead s i sub ∧
      m = sub ∧ thisArg = .object i ∧ t = s
  | .borrowed name receiver =>
    ∃ i, ObjectBox.lookup s.heap name = some (.object i) ∧ identify i = some m ∧
      ClassBoxed.Data s.heap i (key "call") (.object KeyedTable.callId) ∧ Evaluated s thisArg t receiver

def invoke (s : State) (r : Receiver) (args : List Operand) : Option (Action × State) := do
  let (m,v,t) ← resolve s r
  let (vs,u) ← KeyedTable.collect eval t args
  return (.call u.reg m v vs,u)

def Invoked (s : State) (r : Receiver) (args : List Operand) (a : Action) (z : State) :=
  ∃ m v t vs, Resolved s m v t r ∧ KeyedTable.Collected eval t args vs z ∧ a = .call z.reg m v vs

variable {s t z : State} {m : Method} {v : V} {r : Receiver} {args : List Operand} {a : Action}

theorem known {x i} (ok : bound s x = some i) : ObjectBox.lookup s.heap x = some (.object i) := by
  obtain ⟨v,hit,done⟩ := unpack ok
  cases v with
  | object => cases done;exact hit
  | _ => cases done

theorem resolved (ok : resolve s r = some (m,v,t)) : Resolved s m v t r := by
  cases r with
  | direct =>
    obtain ⟨_,lookup,more⟩ := unpack ok
    obtain ⟨⟨⟩,read,done⟩ := unpack more
    cases done
    exact ⟨_,known lookup,KeyedTable.verify_iff.mp read,rfl,rfl,rfl⟩
  | borrowed =>
    obtain ⟨_,lookup,more⟩ := unpack ok
    obtain ⟨_,selected,more⟩ := unpack more
    obtain ⟨⟨⟩,read,more⟩ := unpack more
    obtain ⟨⟨_,_⟩,made,done⟩ := unpack more
    cases done
    exact ⟨_,known lookup,selected,KeyedTable.verify_iff.mp read,evaluated made⟩

theorem invoked (ok : invoke s r args = some (a,z)) : Invoked s r args a z := by
  obtain ⟨⟨_,_,_⟩,select,more⟩ := unpack ok
  obtain ⟨⟨_,_⟩,collected,done⟩ := unpack more
  cases done
  exact ⟨_,_,_,_,resolved select,KeyedTable.collected_iff.mp collected,rfl⟩

theorem invoke_unbound (ok : invoke s r args = some (a,z)) : output a = none := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := invoked ok
  rfl
end JsProof.Test262.WeakLife
