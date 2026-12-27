import Test262ObjectTag

/-!
Derived observations for a changed descriptor, a deleted iterator tag,
and a revocation that occurs within Get. The initial intrinsic table uses
the same symbol identity and data descriptors as PrimitiveSurface.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
variable {h t : World} {i : ObjectId} {o : Object} {v : V}

theorem defined {cfg : Option Bool} {getter : Bool}
    (ok : install h i cfg getter v = some t) :
    link h i = .ordinary ∧
    let input := allocate h (spec cfg getter v)
    ∃ d u before after,
      Objects.Properties.toDescriptor attrs input.2 input.2.nodes.length input.1 =
        some (.normal d,u) ∧
      d.valid = true ∧ u.node i = some before ∧ Objects.Properties.Applied before tagKey d after ∧
      t.node i = some after ∧ t = u.setNode i after := by
  rw [install] at ok
  obtain ⟨_,plain,ok⟩ := unpack ok
  obtain ⟨⟨r,u⟩,written,ok⟩ := unpack ok
  cases r with
  | normal value =>
    cases value with
    | object j =>
      obtain ⟨_,same,done⟩ := unpack ok
      have eq : j = i := of_decide_eq_true (guarded same)
      cases done
      cases eq
      exact ⟨of_decide_eq_true (guarded plain),Objects.Properties.successful_definition written⟩
    | _ => cases ok
  | _ => cases ok

theorem removed (ok : Properties.delete h i tagKey = some (.normal true,t)) :
    ∃ o, t.node i = some o ∧ o.own tagKey = none := by
  rw [Properties.delete] at ok
  cases node : h.node i with
  | none => rw [node] at ok; cases ok
  | some obj =>
    rw [node] at ok
    dsimp only at ok
    cases own : obj.own tagKey with
    | none => rw [own] at ok; cases ok; exact ⟨obj,node,own⟩
    | some d =>
      rw [own] at ok
      dsimp only at ok
      cases config : d.configurable with
      | false => rw [config] at ok; cases ok
      | true =>
        rw [config] at ok
        cases ok
        exact ⟨_,Heap.node_setNode node _,Object.own_erase _ _⟩

theorem iterator_fallback {base parent : Object} {s : Option ObjectId} {n : Nat}
    (atBase : h.node i = some base) (deleted : base.own tagKey = none)
    (proto : base.prototype = some iteratorPrototype)
    (atParent : h.node iteratorPrototype = some parent)
    (entry : parent.own tagKey = some (.accessor (some iteratorGetter) s false true)) :
    Get call h i tagKey v (n+2)
      (.normal (str "Iterator"),record h (.callback iteratorGetter v [])) :=
  ⟨_,.parent atBase deleted proto (.own atParent entry),.getter⟩

theorem revoked (h : World) (i : ObjectId) :
    link (revoke h i) i = .revoked ∧ (revoke h i).nodes = h.nodes := by
  rw [revoke]
  cases already : h.extra.revoked.contains i with
  | true =>
    change link h i = _ ∧ _
    rw [link,already]; exact ⟨rfl,rfl⟩
  | false =>
    refine ⟨?_,rfl⟩
    rw [link]
    have now : (i::h.extra.revoked).contains i = true := by
      rw [List.contains_cons]
      have equal : (i == i) = true := decide_eq_true rfl
      rw [equal]; rfl
    exact ite_eq_left now

theorem revoke_silent {x : String} (ok : revokeHandle h x = some t) :
    ∃ target, link t target = .revoked ∧ t.nodes = h.nodes := by
  rw [revokeHandle] at ok
  obtain ⟨value,_,ok⟩ := unpack ok
  cases value with
  | object owner =>
    obtain ⟨_,_,ok⟩ := unpack ok
    obtain ⟨obj,_,ok⟩ := unpack ok
    cases slot : obj.own (key "revoke") with
    | none => rw [slot] at ok; cases ok
    | some d =>
      rw [slot] at ok
      cases d with
      | accessor => cases ok
      | data fn =>
        cases fn with
        | object id =>
          dsimp only at ok
          cases body : callback h id with
          | none => rw [body] at ok; cases ok
          | some a =>
            rw [body] at ok
            cases a with
            | revoke target =>
              cases ok
              exact ⟨target,revoked (record h (.callback id (.object owner) [])) target⟩
            | _ => cases ok
        | _ => cases ok
  | _ => cases ok

theorem method_descriptor :
    ∃ fn, initial.node stringMethod = some fn ∧ fn.own (key "prototype") = none ∧
      fn.prototype = functionParent :=
  ⟨ObjectBox.functionObject 0,rfl,rfl,rfl⟩

theorem symbol_tag :
    tagKey = PrimitiveHome.tagKey ∧
    (initial.node Brand.symbol.prototype).bind (fun o => o.own tagKey) =
      some (PrimitiveSurface.metadata .symbol) ∧
    (initial.node Brand.bigint.prototype).bind (fun o => o.own tagKey) =
      some (PrimitiveSurface.metadata .bigInt) :=
  ⟨rfl,rfl,rfl⟩
end JsProof.Test262.ObjectTag
