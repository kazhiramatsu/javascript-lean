import Test262ErmLocalReentry

/-!
The optimized execution is accepted only with the matching receiver and post-push disposed state. Every inner disposal callback implementation then yields the same result and leaves all state unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmLocal
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

theorem captured {s n c t} (ok : prepareEntry s n = some (c,t)) :
    c.item = n ∧ c.pending t := by
  unfold prepareEntry at ok
  obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨out,_⟩,_,ok⟩ := Assign.bind_some_iff.mp ok
  cases out with
  | error => cases ok
  | ok v =>
    cases v with
    | object id =>
      obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,slot,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      have active := ResourceStack.gate.mp slot
      exact ⟨rfl,active⟩
    | _ => cases ok

structure Reentered (n expected : Nat) (h out : World) : Prop where
  trace : ∃ s c t u f,
    setup h = some s ∧ prepareEntry s n = some (c,t) ∧ c.item = n ∧ c.pending t ∧
    ResourceEffect.Log.push c.env (c.closed t) "values" (num n) = some u ∧
    Resources.dispose 39 (nested c) (.object c.stack) t = some (.ok (.ok .undef),u) ∧
    (∀ call, Resources.dispose 39 call (.object c.stack) u = some (.ok (.ok .undef),u)) ∧
    ResourceEffect.compare ⟨c.env,u⟩ false "values" [.constant (num expected)] = some f ∧
    out = f.heap

theorem reentry_ok {n expected h out} (ok : reenter n expected h = some out) :
    Reentered n expected h out := by
  obtain ⟨s,setup',ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,t⟩,start,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,write,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨i,resolve,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,eq,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,closed,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨f,check,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  obtain ⟨item,pending⟩ := captured start
  have id : i = c.stack := ResourceStack.gate.mp eq
  rw [id] at resolve
  obtain ⟨one,twice⟩ := reentered pending write resolve (ResourceStack.gate.mp closed)
  rw [item] at write
  exact ⟨s,c,t,u,f,setup',start,item,pending,write,one,twice,check,rfl⟩

theorem final_values {env h f expected}
    (ok : ResourceEffect.compare ⟨env,h⟩ false "values" [.constant (num expected)] = some f) :
    ∃ i o, ResourceEffect.ref env h "values" = some i ∧ h.node i = some o ∧
      Arrays.lengthOf o = some (1,true) ∧ o.own (Assign.indexKey 0) = some (.fresh (num expected)) := by
  obtain ⟨i,vs,o,_,_,ref,node,_,_,_,_,vals,_,_,len,items⟩ :=
    ResourceEffect.compared ok
  have eq : [num expected] = vs := Option.some.inj vals
  subst vs
  exact ⟨i,o,ref,node,len,items 0 _ rfl⟩

end JsProof.Test262.ErmLocal
