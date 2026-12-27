import Test262ObjectLineageRun

/-!
The result relation exposes all subexpression states and the actual
operation invoked. A successful evaluation cannot discard a failed
conversion or use an operand from a different heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLineage
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev CompletionOf := Objects.Completion V

def Evaluates (h : World) (e : Term) (r : CompletionOf) (t : World) : Prop :=
  match e with
  | .read v => ∃ x, operand h v = some (x,t) ∧ r = .normal x
  | .inspect view v => ∃ x y, operand h v = some (x,t) ∧ inspect t view x = some y ∧ r = .normal y
  | .get reflect input =>
    ∃ x u s, operand h input = some (x,u) ∧
      (if reflect then Lineage.reflectGet u x else Lineage.objectGet realm u x) = some (r,s) ∧
      t = record s (.get reflect x r)
  | .contains through recv input =>
    ∃ v u x s result final, operand h recv = some (v,u) ∧
      (through || available u v) = true ∧ operand u input = some (x,s) ∧
      Lineage.isPrototypeOf realm s v x = some (result,final) ∧
      r = result.map flag ∧ t = record final (.membership v x result)
  | .test input target =>
    ∃ x u fn s, operand h input = some (x,u) ∧ operand u target = some (fn,s) ∧
      instanceOf s x fn = some (r,t)
  | .create proto source =>
    ∃ x u props s final, operand h proto = some (x,u) ∧
      propertiesArg u source = some (props,s) ∧ ordinaryCreate s x props = some (r,final) ∧
      t = record final (.created x r)
  | .invoke kind target args =>
    ∃ fn u xs s, operand h target = some (fn,u) ∧ arguments u args = some (xs,s) ∧
      invoke s kind fn xs = some (r,t)

variable {h t : World} {e : Term} {r : CompletionOf} {v : V}

theorem evaluate_iff : evaluate h e = some (r,t) ↔ Evaluates h e r t := by
  cases e with
  | read input =>
    rw [evaluate,Evaluates]
    constructor
    · intro ok
      obtain ⟨⟨x,u⟩,seen,ok⟩ := unpack ok
      cases ok
      exact ⟨x,seen,rfl⟩
    · rintro ⟨x,seen,rfl⟩
      exact repack seen rfl
  | inspect view input =>
    rw [evaluate,Evaluates]
    constructor
    · intro ok
      obtain ⟨⟨x,u⟩,seen,ok⟩ := unpack ok
      obtain ⟨y,observed,ok⟩ := unpack ok
      cases ok
      exact ⟨x,y,seen,observed,rfl⟩
    · rintro ⟨x,y,seen,observed,rfl⟩
      exact repack seen (repack observed rfl)
  | get reflect input =>
    rw [evaluate,Evaluates]
    constructor
    · intro ok
      obtain ⟨⟨x,u⟩,seen,ok⟩ := unpack ok
      change query u reflect x = _ at ok
      rw [query] at ok
      obtain ⟨⟨y,s⟩,actual,ok⟩ := unpack ok
      cases ok
      exact ⟨x,u,s,seen,actual,rfl⟩
    · rintro ⟨x,u,s,seen,actual,rfl⟩
      refine repack seen ?_
      change query u reflect x = _
      rw [query]
      exact repack actual rfl
  | contains through recv input =>
    rw [evaluate,Evaluates]
    constructor
    · intro ok
      obtain ⟨⟨v,u⟩,left,ok⟩ := unpack ok
      obtain ⟨_,gate,ok⟩ := unpack ok
      obtain ⟨⟨x,s⟩,right,ok⟩ := unpack ok
      change membership s v x = _ at ok
      rw [membership] at ok
      obtain ⟨⟨result,final⟩,actual,ok⟩ := unpack ok
      cases ok
      exact ⟨v,u,x,s,result,final,left,guarded gate,right,actual,rfl,rfl⟩
    · rintro ⟨v,u,x,s,result,final,left,gate,right,actual,rfl,rfl⟩
      refine repack left (repack (x := ()) ?_ (repack right ?_))
      · change (guard (through || available u v) : Option Unit) = _
        rw [gate]
        rfl
      · change membership s v x = _
        rw [membership]
        exact repack actual rfl
  | test input target =>
    rw [evaluate,Evaluates]
    constructor
    · intro ok
      obtain ⟨⟨x,u⟩,left,ok⟩ := unpack ok
      obtain ⟨⟨fn,s⟩,right,ok⟩ := unpack ok
      exact ⟨x,u,fn,s,left,right,ok⟩
    · rintro ⟨x,u,fn,s,left,right,actual⟩
      exact repack left (repack right actual)
  | create proto source =>
    rw [evaluate,Evaluates]
    constructor
    · intro ok
      obtain ⟨⟨x,u⟩,left,ok⟩ := unpack ok
      obtain ⟨⟨props,s⟩,right,ok⟩ := unpack ok
      change create s x props = _ at ok
      rw [create] at ok
      obtain ⟨⟨result,final⟩,actual,ok⟩ := unpack ok
      cases ok
      exact ⟨x,u,props,s,final,left,right,actual,rfl⟩
    · rintro ⟨x,u,props,s,final,left,right,actual,rfl⟩
      refine repack left (repack right ?_)
      change create s x props = _
      rw [create]
      exact repack actual rfl
  | invoke kind target args =>
    rw [evaluate,Evaluates]
    constructor
    · intro ok
      obtain ⟨⟨fn,u⟩,left,ok⟩ := unpack ok
      obtain ⟨⟨xs,s⟩,right,ok⟩ := unpack ok
      exact ⟨fn,u,xs,s,left,right,ok⟩
    · rintro ⟨fn,u,xs,s,left,right,actual⟩
      exact repack left (repack right actual)

theorem normal_iff : normal h e = some (v,t) ↔ Evaluates h e (.normal v) t := by
  rw [normal,← evaluate_iff]
  constructor
  · intro ok
    obtain ⟨⟨res,s⟩,seen,ok⟩ := unpack ok
    cases res with
    | normal _ => cases ok; exact seen
    | _ => cases ok
  · intro seen
    exact repack seen rfl

theorem Evaluates.unique {u : World} {other : CompletionOf}
    (a : Evaluates h e r t) (b : Evaluates h e other u) : r = other ∧ t = u := by
  have eq := Option.some.inj ((evaluate_iff.mpr a).symm.trans (evaluate_iff.mpr b))
  cases eq
  exact ⟨rfl,rfl⟩
end JsProof.Test262.ObjectLineage
