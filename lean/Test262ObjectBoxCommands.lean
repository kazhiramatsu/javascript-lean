import Test262ObjectBoxEval

/-!
Every harness assertion links its observed values and exceptional outcome
to the original operands. Instantiation and execution preserve source order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectBox
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Step (h : World) (c : Command) (t : World) : Prop :=
  match c with
  | .declaration x (some e) => ∃ v u, Evaluates h e v u ∧ t = put u x v
  | .same positive lhs rhs =>
    ∃ a u b s, Evaluates h lhs a u ∧ Evaluates u rhs b s ∧
      decide (a = b) = positive ∧ t = record s (.same positive a b)
  | .assert e => ∃ u, Evaluates h e (flag true) u ∧ t = record u (.assertion (flag true))
  | .throws e => ∃ v u s, Evaluates h e v u ∧ Converted u .valueOf v .typeError s ∧
      t = record s .caught
  | _ => step h c = some t

variable {h t : World} {c : Command} {cs : List Command}

theorem step_iff : step h c = some t ↔ Step h c t := by
  cases c with
  | declaration name init =>
    cases init with
    | none => rfl
    | some e =>
      rw [Step,step]
      constructor
      · intro ok
        obtain ⟨⟨v,u⟩,ran,ok⟩ := unpack ok
        cases ok
        exact ⟨v,u,evaluate_iff.mp ran,rfl⟩
      · rintro ⟨v,u,ran,rfl⟩
        exact repack (evaluate_iff.mpr ran) rfl
  | same positive lhs rhs =>
    rw [Step,step]
    constructor
    · intro ok
      obtain ⟨⟨a,u⟩,left,ok⟩ := unpack ok
      obtain ⟨⟨b,s⟩,right,ok⟩ := unpack ok
      obtain ⟨_,eq,ok⟩ := unpack ok
      cases ok
      exact ⟨a,u,b,s,evaluate_iff.mp left,evaluate_iff.mp right,of_decide_eq_true (guarded eq),rfl⟩
    · rintro ⟨a,u,b,s,left,right,eq,rfl⟩
      refine repack (evaluate_iff.mpr left) <| repack (evaluate_iff.mpr right) ?_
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
      exact ⟨u,evaluate_iff.mp input,rfl⟩
    · rintro ⟨u,input,rfl⟩
      exact repack (evaluate_iff.mpr input) rfl
  | throws input =>
    rw [Step,step]
    constructor
    · intro ok
      obtain ⟨⟨v,u⟩,arg,ok⟩ := unpack ok
      obtain ⟨⟨result,s⟩,ran,ok⟩ := unpack ok
      cases result with
      | typeError =>
        cases ok
        exact ⟨v,u,s,evaluate_iff.mp arg,convert_iff.mp ran,rfl⟩
      | _ => cases ok
    · rintro ⟨v,u,s,arg,ran,rfl⟩
      exact repack (evaluate_iff.mpr arg) (repack (convert_iff.mpr ran) rfl)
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
end JsProof.Test262.ObjectBox
