import Test262ObjectLineageEval

/-!
Every successful check yields actual evaluations for the assertions,
assignments and caught errors. Prior writes and the lexical order of
each assertion remain visible in the execution relation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLineage
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Bound (h : World) (x : String) (expr : Term) (t : World) : Prop :=
  (lookup h x).isSome = true ∧ ∃ v u, Evaluates h expr (.normal v) u ∧ assign u x v = some t

def Step (h : World) (c : Command) (t : World) : Prop :=
  match c with
  | .declare x (some e) | .assign x e => Bound h x e t
  | .prototype x expr => ∃ id v u,
      lookup h x = some (.object id) ∧ (function h id).isSome = true ∧
      Evaluates h expr (.normal v) u ∧ v ≠ .object globalId ∧ write u id (key "prototype") v = some t
  | .same positive lhs rhs =>
    ∃ a u b s, Evaluates h lhs (.normal a) u ∧ Evaluates u rhs (.normal b) s ∧
      decide (a = b) = positive ∧ t = record s (.same positive a b)
  | .assert e => ∃ u, Evaluates h e (.normal (flag true)) u ∧ t = record u (.assertion (flag true))
  | .throws e => e.catchable = true ∧ ∃ u, Evaluates h e .typeError u ∧ t = record u .caught
  | _ => step h c = some t

variable {h t : World} {c : Command} {cs : List Command}

theorem bound_iff {x : String} {expr : Term} :
    (do
      guard (lookup h x).isSome
      let (v,u) ← normal h expr
      assign u x v) = some t ↔ Bound h x expr t := by
  constructor
  · intro ok
    obtain ⟨_,live,ok⟩ := unpack ok
    obtain ⟨⟨v,u⟩,ran,ok⟩ := unpack ok
    exact ⟨guarded live,v,u,normal_iff.mp ran,ok⟩
  · rintro ⟨live,v,u,ran,ok⟩
    refine repack (x := ()) ?_ (repack (normal_iff.mpr ran) ok)
    rw [live]; rfl

theorem step_iff : step h c = some t ↔ Step h c t := by
  cases c with
  | declare x init =>
    cases init with
    | none => rfl
    | some e => exact bound_iff
  | assign x e => exact bound_iff
  | prototype x e =>
    rw [Step,step,replacePrototype]
    constructor
    · intro ok
      obtain ⟨v,input,ok⟩ := unpack ok
      cases v with
      | object i =>
        obtain ⟨_,user,ok⟩ := unpack ok
        obtain ⟨⟨v,u⟩,ran,ok⟩ := unpack ok
        obtain ⟨_,legal,ok⟩ := unpack ok
        refine ⟨i,v,u,input,guarded user,normal_iff.mp ran,?_,ok⟩
        by_cases eq : v = .object globalId
        · subst v; cases legal
        · exact eq
      | _ => cases ok
    · rintro ⟨i,v,u,input,user,ran,legal,ok⟩
      refine repack input (repack (x := ()) ?_ (repack (normal_iff.mpr ran)
        (repack (x := ()) ?_ ok)))
      · change (guard (function h i).isSome : Option Unit) = _
        rw [user]; rfl
      · change (guard (v ≠ .object globalId) : Option Unit) = _
        rw [guard,ite_eq_left legal];rfl
  | same positive lhs rhs =>
    rw [Step,step]
    constructor
    · intro ok
      obtain ⟨⟨a,u⟩,left,ok⟩ := unpack ok
      obtain ⟨⟨b,s⟩,right,ok⟩ := unpack ok
      obtain ⟨_,eq,ok⟩ := unpack ok
      cases ok
      exact ⟨a,u,b,s,normal_iff.mp left,normal_iff.mp right,of_decide_eq_true (guarded eq),rfl⟩
    · rintro ⟨a,u,b,s,left,right,eq,rfl⟩
      refine repack (normal_iff.mpr left) <| repack (normal_iff.mpr right) ?_
      refine repack (x := ()) ?_ rfl
      change (guard (decide (decide (a = b) = positive)) : Option Unit) = _
      rw [decide_eq_true eq]
      rfl
  | assert e =>
    rw [Step,step]
    constructor
    · intro ok
      obtain ⟨⟨v,u⟩,input,ok⟩ := unpack ok
      obtain ⟨_,eq,ok⟩ := unpack ok
      have identity : v = flag true := of_decide_eq_true (guarded eq)
      subst v
      cases ok
      exact ⟨u,normal_iff.mp input,rfl⟩
    · rintro ⟨u,input,rfl⟩
      exact repack (normal_iff.mpr input) rfl
  | throws e =>
    rw [Step,step]
    constructor
    · intro ok
      obtain ⟨_,gate,ok⟩ := unpack ok
      obtain ⟨⟨result,u⟩,ran,ok⟩ := unpack ok
      cases result with
      | typeError =>
        cases ok
        exact ⟨guarded gate,u,evaluate_iff.mp ran,rfl⟩
      | _ => cases ok
    · rintro ⟨gate,u,ran,rfl⟩
      refine repack (x := ()) ?_ (repack (evaluate_iff.mpr ran) rfl)
      rw [gate]; rfl
  | _ => rfl

inductive Prepared : World → List Command → World → Prop where
  | done {h : World} : Prepared h [] h
  | next {h u t : World} {c : Command} {cs : List Command} : declare h c = some u → Prepared u cs t → Prepared h (c::cs) t

theorem instantiate_iff : instantiate h cs = some t ↔ Prepared h cs t := by
  constructor
  · induction cs generalizing h with
    | nil => intro ok; cases ok; exact .done
    | cons c cs ih =>
      rw [instantiate]
      intro ok
      obtain ⟨u,one,more⟩ := unpack ok
      exact .next one (ih more)
  · intro ok
    induction ok with
    | done => rfl
    | next first _ ih => rw [instantiate]; exact repack first ih

inductive Ran : World → List Command → World → Prop where
  | done {h : World} : Ran h [] h
  | next {h u t : World} {c : Command} {cs : List Command} : Step h c u → Ran u cs t → Ran h (c::cs) t

theorem execute_iff : execute h cs = some t ↔ Ran h cs t := by
  constructor
  · induction cs generalizing h with
    | nil => intro ok; cases ok; exact .done
    | cons c cs ih =>
      rw [execute]
      intro ok
      obtain ⟨u,one,more⟩ := unpack ok
      exact .next (step_iff.mp one) (ih more)
  · intro ok
    induction ok with
    | done => rfl
    | next first _ ih => rw [execute]; exact repack (step_iff.mpr first) ih
end JsProof.Test262.ObjectLineage
