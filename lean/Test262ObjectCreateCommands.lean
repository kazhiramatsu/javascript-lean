import Test262ObjectCreateEvaluation

/-!
A declaration, definition or assertion has to evaluate all its operands.
A successful creation or expected exception carries a derivation for
precisely the source and prototype passed by this execution.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (builtin objectParent functionParent mathId jsonId globalId extraPrototype)

def Phase (h : World) (c : Command) (t : World) : Prop :=
  match c with
  | .declare x expr => ∃ v s, Evaluates h expr v s ∧ assign s x v = some t
  | .create dest spec => ∃ a out, arguments h spec = some a ∧
      Creation.Creates hooks a.heap a.prototype a.source out ∧
      storeResult a dest out = some t
  | .throws expected dest spec =>
    live h dest = true ∧ ∃ a out, arguments h spec = some a ∧
      Creation.Creates hooks a.heap a.prototype a.source out ∧
      expectedError expected out = true ∧ t = record (record out.2 (event a out)) (.caught expected)
  | .define b k desc => ∃ id d s, address h b = some id ∧ Evaluates h desc d s ∧
      Objects.Properties.defineProperty .object hooks s s.nodes.length (.object id) k d =
        some (.normal (.object id),t)
  | .assign b k expr => ∃ id v s, address h b = some id ∧
      (decide (k ≠ key "prototype") || callable h id) = true ∧ Evaluates h expr v s ∧
      Objects.Set hooks.call s id k v (.object id) s.nodes.length (.normal true,t)
  | .remove b k => ∃ id, address h b = some id ∧
      Test262.Properties.delete h id k = some (.normal true,t)
  | .same x y => ∃ a s u, Evaluates h x a s ∧ Evaluates s y a u ∧ t = record u (.same a a)
  | .assert e => ∃ s, Evaluates h e (flag true) s ∧ t = record s (.seen (flag true))
  | .enumerate .. => phase h c = some t

def Step (h : World) (c : Command) (t : World) : Prop :=
  Phase h c t ∧ t.extra.invalid = false

variable {h t : World} {c : Command} {cs : List Command}

theorem phase_iff : phase h c = some t ↔ Phase h c t := by
  cases c with
  | declare x e =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨⟨v,s⟩,ran,ok⟩ := unpack ok
      exact ⟨v,s,evaluate_iff.mp ran,ok⟩
    · rintro ⟨v,s,ran,ok⟩
      exact repack (evaluate_iff.mpr ran) ok
  | create dest spec =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨a,args,ok⟩ := unpack ok
      obtain ⟨out,ran,ok⟩ := unpack ok
      exact ⟨a,out,args,Creation.run_iff.mp ran,ok⟩
    · rintro ⟨a,out,args,ran,ok⟩
      exact repack args (repack (Creation.run_iff.mpr ran) ok)
  | throws expected dest spec =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨_,valid,ok⟩ := unpack ok
      obtain ⟨a,args,ok⟩ := unpack ok
      obtain ⟨out,ran,ok⟩ := unpack ok
      obtain ⟨_,caught,ok⟩ := unpack ok
      cases ok
      exact ⟨guarded valid,a,out,args,Creation.run_iff.mp ran,guarded caught,rfl⟩
    · rintro ⟨valid,a,out,args,ran,caught,rfl⟩
      refine repack (x := ()) ?_ (repack args (repack (Creation.run_iff.mpr ran)
        (repack (x := ()) ?_ rfl)))
      · rw [valid]; rfl
      · rw [caught]; rfl
  | define b k desc =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨id,addr,ok⟩ := unpack ok
      obtain ⟨⟨d,s⟩,attrs,ok⟩ := unpack ok
      obtain ⟨⟨r,u⟩,ran,ok⟩ := unpack ok
      cases r with
      | normal v =>
        obtain ⟨_,same,final⟩ := unpack ok
        have eq : v = .object id := of_decide_eq_true (guarded same)
        cases final
        cases eq
        exact ⟨id,d,s,addr,evaluate_iff.mp attrs,ran⟩
      | _ => cases ok
    · rintro ⟨id,d,s,addr,attrs,ran⟩
      refine repack addr (repack (evaluate_iff.mpr attrs) (repack ran (repack (x := ()) ?_ rfl)))
      change (guard (decide (Objects.Value.object id = .object id)) : Option Unit) = _
      rw [decide_eq_true (rfl : Objects.Value.object id = .object id)]
      rfl
  | assign b k e =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨id,addr,ok⟩ := unpack ok
      obtain ⟨_,valid,ok⟩ := unpack ok
      obtain ⟨⟨v,s⟩,val,ok⟩ := unpack ok
      obtain ⟨⟨r,u⟩,ran,ok⟩ := unpack ok
      cases r with
      | normal flag =>
        cases flag with
        | false => cases ok
        | true => cases ok; exact ⟨id,v,s,addr,guarded valid,evaluate_iff.mp val,Objects.set_iff.mpr ran⟩
      | _ => cases ok
    · rintro ⟨id,v,s,addr,valid,val,ran⟩
      refine repack addr (repack (x := ()) ?_ (repack (evaluate_iff.mpr val)
        (repack (Objects.set_iff.mp ran) rfl)))
      rw [valid]; rfl
  | remove b k =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨id,addr,ok⟩ := unpack ok
      obtain ⟨⟨r,u⟩,ran,ok⟩ := unpack ok
      cases r with
      | normal flag =>
        cases flag with
        | false => cases ok
        | true => cases ok; exact ⟨id,addr,ran⟩
      | _ => cases ok
    · rintro ⟨id,addr,ran⟩
      exact repack addr (repack ran rfl)
  | same x y =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨⟨a,s⟩,left,ok⟩ := unpack ok
      obtain ⟨⟨b,u⟩,right,ok⟩ := unpack ok
      obtain ⟨_,eq,ok⟩ := unpack ok
      cases (Test262.Properties.same_iff a b).mp (guarded eq)
      cases ok
      exact ⟨a,s,u,evaluate_iff.mp left,evaluate_iff.mp right,rfl⟩
    · rintro ⟨a,s,u,left,right,rfl⟩
      refine repack (evaluate_iff.mpr left) (repack (evaluate_iff.mpr right)
        (repack (x := ()) ?_ rfl))
      rw [(Test262.Properties.same_iff a a).mpr rfl]; rfl
  | assert e =>
    rw [phase,Phase]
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
  | enumerate => rfl

theorem step_iff : step h c = some t ↔ Step h c t := by
  rw [step,Step]
  constructor
  · intro ok
    obtain ⟨s,ran,ok⟩ := unpack ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    cases ok
    refine ⟨phase_iff.mp ran,?_⟩
    have yes : (!t.extra.invalid) = true := guarded valid
    cases bad : t.extra.invalid with
    | false => rfl
    | true => rw [bad] at yes; cases yes
  · rintro ⟨ran,valid⟩
    refine repack (phase_iff.mpr ran) (repack (x := ()) ?_ rfl)
    rw [valid]; rfl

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
end JsProof.Test262.ObjectCreate
