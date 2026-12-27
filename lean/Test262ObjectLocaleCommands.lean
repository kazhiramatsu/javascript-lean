import Test262ObjectLocaleEffects

/-!
Derive both assertion operands from a common execution and bind exception
expectations to the precise failed invocation. A helper readback keeps
its original holder intact.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLocale
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Result (h : World) (expr : Expr) (v : V) (t : World) : Prop :=
  match expr with
  | .call isLocale r => Called h isLocale r (.normal v,t)
  | e => evaluate h e = some (v,t)

variable {h t : World} {c : Command} {v : V} {expr : Expr}

theorem eval_iff : evaluate h expr = some (v,t) ↔ Result h expr v t := by
  cases expr with
  | call locale receiver =>
    rw [evaluate,Result]
    constructor
    · intro ok
      obtain ⟨⟨r,u⟩,ran,ok⟩ := unpack ok
      cases r with
      | normal => cases ok; exact method_iff.mp ran
      | _ => cases ok
    · intro called; exact repack (method_iff.mpr called) rfl
  | _ => exact Iff.rfl

def Phase (h : World) (c : Command) (t : World) : Prop :=
  match c with
  | .same x y => ∃ v s u, Result h x v s ∧ Result s y v u ∧ t = record u (.same v v)
  | .throws source => ∃ u, Called h true source (.typeError,u) ∧ t = record u .rejected
  | .check b p => ∃ u, query h p = some (b,u) ∧ t = record u (.test b)
  | .save x => ∃ u v, read h lengthKey = some (v,u) ∧ put u x v = some t
  | .loop _ => ready h = true ∧ quiet h h.nodes.length (some localeId) = true ∧ t = h
  | .verify s =>
    ready h = true ∧
      let (id,u) := closure h (.trial s)
      frozen u (.object id) = true ∧ t = record u (.checkedWritable id)
  | .update p => patch h p = some t

def Step (h : World) (c : Command) (t : World) : Prop :=
  Phase h c t ∧ t.extra.invalid = false

theorem phase_iff : phase h c = some t ↔ Phase h c t := by
  cases c with
  | update => exact Iff.rfl
  | same x y =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨⟨v,s⟩,lhs,ok⟩ := unpack ok
      obtain ⟨⟨w,u⟩,rhs,ok⟩ := unpack ok
      obtain ⟨_,eq,ok⟩ := unpack ok
      cases (Properties.same_iff _ _).mp (guarded eq)
      cases ok
      exact ⟨v,s,u,eval_iff.mp lhs,eval_iff.mp rhs,rfl⟩
    · rintro ⟨v,s,u,lhs,rhs,rfl⟩
      refine repack (eval_iff.mpr lhs) (repack (eval_iff.mpr rhs)
        (repack (x := ()) ?_ rfl))
      rw [(Properties.same_iff v v).mpr rfl]; rfl
  | throws source =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨⟨r,u⟩,ran,ok⟩ := unpack ok
      cases r with
      | typeError => cases ok; exact ⟨u,method_iff.mp ran,rfl⟩
      | _ => cases ok
    · rintro ⟨u,ran,rfl⟩
      exact repack (method_iff.mpr ran) rfl
  | check b p =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨⟨w,u⟩,result,ok⟩ := unpack ok
      obtain ⟨_,same,ok⟩ := unpack ok
      cases ok
      cases of_decide_eq_true (guarded same)
      exact ⟨u,result,rfl⟩
    · rintro ⟨u,result,rfl⟩
      refine repack result (repack (x := ()) ?_ rfl)
      rw [decide_eq_true (rfl : b = b)]
      rfl
  | save x =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨⟨w,u⟩,value,ok⟩ := unpack ok
      exact ⟨u,w,value,ok⟩
    · rintro ⟨u,w,value,changed⟩; exact repack value changed
  | loop x =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨_,validated,ok⟩ := unpack ok
      have good := guarded validated
      rw [Bool.and_eq_true] at good
      cases ok
      exact ⟨good.1,good.2,rfl⟩
    · rintro ⟨active,silent,rfl⟩
      rw [active,silent]; rfl
  | verify s =>
    rw [phase,Phase,verify]
    constructor
    · intro ok
      obtain ⟨_,active,ok⟩ := unpack ok
      obtain ⟨_,valid,ok⟩ := unpack ok
      cases ok
      exact ⟨guarded active,guarded valid,rfl⟩
    · rintro ⟨active,valid,rfl⟩
      exact repack (x := ()) (by rw [active]; rfl) (repack (x := ()) (by rw [valid]; rfl) rfl)

theorem step_iff : step h c = some t ↔ Step h c t := by
  rw [step]
  constructor
  · intro ok
    obtain ⟨s,ran,ok⟩ := unpack ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    cases ok
    exact ⟨phase_iff.mp ran,of_decide_eq_true (guarded valid)⟩
  · rintro ⟨ran,valid⟩
    refine repack (phase_iff.mpr ran) (repack (x := ()) ?_ rfl)
    rw [decide_eq_true valid]; rfl

theorem Step.loop_empty {x : String} (ran : Step h (.loop x) t) :
    t = h ∧ ∀ k, ¬ Properties.Enumerates h localeId k :=
  ⟨ran.1.2.2,fun _ => no_keys ran.1.2.1⟩

theorem Step.unwritable {s : Text} (ran : Step h (.verify s) t) :
    let (id,u) := closure h (.trial s)
    (∃ old, old ≠ .object id ∧ Properties.WriteProbe call u localeId lengthKey old
      (.object id) false u) ∧ t = record u (.checkedWritable id) :=
  ⟨write_probe ran.1.2.1,ran.1.2.2⟩
end JsProof.Test262.ObjectLocale
