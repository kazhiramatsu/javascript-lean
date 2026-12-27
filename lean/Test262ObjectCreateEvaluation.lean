import Test262ObjectCreateRun
import ObjectRules

/-!
Relate the expression evaluator to ordinary lookup, short-circuit and
ordered field initialization. A failed read cannot become an undefined
result or justify a caught exception.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (builtin objectParent functionParent mathId jsonId globalId extraPrototype)

def Evaluates (h : World) (e : Expr) (v : V) (t : World) : Prop :=
  match e with
  | .put earlier k expr => ∃ i s value u o,
      Evaluates h earlier (.object i) s ∧ Evaluates s expr value u ∧
      u.node i = some o ∧ v = .object i ∧ t = u.setNode i (o.put k (.fresh value))
  | .lookup b k => ∃ i, address h b = some i ∧
      Objects.Get hooks.call h i k (.object i) h.nodes.length (.normal v,t)
  | .own b k => ∃ i o, address h b = some i ∧
      Lineage.contains h i Brand.ordinary.prototype = some true ∧
      h.node i = some o ∧ v = flag (o.own k).isSome ∧ t = h
  | .typeOf x => ∃ a, Evaluates h x a t ∧ v = typeof t a
  | .strict x y => ∃ a s b, Evaluates h x a s ∧ Evaluates s y b t ∧
      v = flag (ObjectBox.strict a b)
  | .both x y => ∃ a s, Evaluates h x a s ∧
      if ObjectBox.truth a then Evaluates s y v t else v = a ∧ t = s
  | _ => evaluate h e = some (v,t)

variable {h t : World} {e : Expr} {v : V}

theorem evaluate_iff : evaluate h e = some (v,t) ↔ Evaluates h e v t := by
  induction e generalizing h t v with
  | put earlier k expr left right =>
    rw [evaluate,Evaluates]
    constructor
    · intro ok
      obtain ⟨⟨base,s⟩,init,ok⟩ := unpack ok
      cases base with
      | object i =>
        obtain ⟨⟨value,u⟩,val,ok⟩ := unpack ok
        obtain ⟨o,node,ok⟩ := unpack ok
        cases ok
        exact ⟨i,s,value,u,o,left.mp init,right.mp val,node,rfl,rfl⟩
      | _ => cases ok
    · rintro ⟨i,s,value,u,o,init,val,node,rfl,rfl⟩
      exact repack (left.mpr init) (repack (right.mpr val) (repack node rfl))
  | lookup b k =>
    rw [evaluate,Evaluates]
    constructor
    · intro ok
      obtain ⟨i,addr,ok⟩ := unpack ok
      obtain ⟨⟨r,s⟩,read,ok⟩ := unpack ok
      cases r with
      | normal a => cases ok; exact ⟨i,addr,Objects.get_iff.mpr read⟩
      | _ => cases ok
    · rintro ⟨i,addr,read⟩
      exact repack addr (repack (Objects.get_iff.mp read) rfl)
  | own b k =>
    rw [evaluate,Evaluates]
    constructor
    · intro ok
      obtain ⟨i,addr,ok⟩ := unpack ok
      obtain ⟨onPath,path,ok⟩ := unpack ok
      obtain ⟨_,yes,ok⟩ := unpack ok
      obtain ⟨o,node,ok⟩ := unpack ok
      cases ok
      cases guarded yes
      exact ⟨i,o,addr,path,node,rfl,rfl⟩
    · rintro ⟨i,o,addr,path,node,rfl,rfl⟩
      exact repack addr (repack path (repack (x := ()) rfl (repack node rfl)))
  | typeOf x ih =>
    rw [evaluate,Evaluates]
    constructor
    · intro ok
      obtain ⟨⟨a,s⟩,val,ok⟩ := unpack ok
      cases ok
      exact ⟨a,ih.mp val,rfl⟩
    · rintro ⟨a,val,rfl⟩
      exact repack (ih.mpr val) rfl
  | strict x y left right =>
    rw [evaluate,Evaluates]
    constructor
    · intro ok
      obtain ⟨⟨a,s⟩,lhs,ok⟩ := unpack ok
      obtain ⟨⟨b,u⟩,rhs,ok⟩ := unpack ok
      cases ok
      exact ⟨a,s,b,left.mp lhs,right.mp rhs,rfl⟩
    · rintro ⟨a,s,b,lhs,rhs,rfl⟩
      exact repack (left.mpr lhs) (repack (right.mpr rhs) rfl)
  | both x y left right =>
    rw [evaluate,Evaluates]
    constructor
    · intro ok
      obtain ⟨⟨a,s⟩,lhs,ok⟩ := unpack ok
      change (if ObjectBox.truth a then evaluate s y else some (a,s)) = some (v,t) at ok
      refine ⟨a,s,left.mp lhs,?_⟩
      cases gate : ObjectBox.truth a with
      | true => rw [gate] at ok; exact right.mp ok
      | false => rw [gate] at ok; cases ok; exact ⟨rfl,rfl⟩
    · rintro ⟨a,s,lhs,rhs⟩
      refine repack (left.mpr lhs) ?_
      change (if ObjectBox.truth a then evaluate s y else some (a,s)) = some (v,t)
      cases gate : ObjectBox.truth a with
      | true => rw [gate] at rhs; exact right.mpr rhs
      | false =>
        rw [gate] at rhs
        obtain ⟨rfl,rfl⟩ := rhs
        rfl
  | _ => rfl
end JsProof.Test262.ObjectCreate
