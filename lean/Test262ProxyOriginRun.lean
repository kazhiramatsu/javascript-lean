import Test262ProxyOriginRules

/-!
Production of the Test262 assertions. Compare both the constructor and its realm.
A capture may be observable even when the enclosing operation raises TypeError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Event where
  | caught (m : Method) (cause : Cause)
  | array (m : Method)
  | descriptor (d : Fields)
  deriving Repr
abbrev Action := List Event × World

def step (h : World) : Command → Option Action
  | .change c => do return ([],← h.change c)
  | .revoke => do return ([],← h.revoke)
  | .throws expected op => do
    let e ← invoke h op
    let .raised c := e.decision | none
    guard (decide (c.kind = expected) && e.origin 0 h.plan.origin.handler == 0)
    return ([.caught e.method c],e.commit 0 h)
  | .perform op => do
    let e ← invoke h op
    let .accepted := e.decision | none
    return ([],e.commit 0 h)
  | .array op => do
    let e ← invoke h op
    let .arguments := e.decision | none
    guard (e.origin 0 h.plan.origin.handler == 0)
    return ([.array e.method],e.commit 0 h)
  | .descriptor => do
    let (realm,d) ← h.saved
    guard (realm == 0)
    return ([.descriptor d],h)

inductive Step (h : World) : Command → Action → Prop where
  | change : h.change c = some t → Step h (.change c) ([],t)
  | revoke : h.revoke = some t → Step h .revoke ([],t)
  | throws {e : Effect} : Invokes h op e → e.decision = .raised c →
    e.origin 0 h.plan.origin.handler = 0 →
    Step h (.throws c.kind op) ([.caught e.method c],e.commit 0 h)
  | perform {e : Effect} : Invokes h op e → e.decision = .accepted →
    Step h (.perform op) ([],e.commit 0 h)
  | array {e : Effect} : Invokes h op e → e.decision = .arguments →
    e.origin 0 h.plan.origin.handler = 0 →
    Step h (.array op) ([.array e.method],e.commit 0 h)
  | descriptor : h.saved = some (0,d) → Step h .descriptor ([.descriptor d],h)

theorem step_iff {h c out} : step h c = some out ↔ Step h c out := by
  constructor
  · intro ok
    cases c with
    | change =>
      rw [step] at ok
      obtain ⟨t,hit,ok⟩ := unpack ok
      cases ok; exact .change hit
    | revoke =>
      rw [step] at ok
      obtain ⟨t,hit,ok⟩ := unpack ok
      cases ok; exact .revoke hit
    | throws expected op =>
      rw [step] at ok
      obtain ⟨e,hit,ok⟩ := unpack ok
      cases hd : e.decision with
      | arguments | accepted => rw [hd] at ok; cases ok
      | raised cause =>
        rw [hd] at ok
        obtain ⟨_,checked,ok⟩ := unpack ok
        cases ok
        have valid := guarded checked
        rw [Bool.and_eq_true] at valid
        obtain ⟨kind,realm⟩ := valid
        have eq : cause.kind = expected := of_decide_eq_true kind
        subst expected
        exact .throws (invoke_iff.mp hit) hd (Nat.eq_of_beq_eq_true realm)
    | perform =>
      rw [step] at ok
      obtain ⟨e,hit,ok⟩ := unpack ok
      cases hd : e.decision with
      | arguments | raised => rw [hd] at ok; cases ok
      | accepted => rw [hd] at ok; cases ok; exact .perform (invoke_iff.mp hit) hd
    | array =>
      rw [step] at ok
      obtain ⟨e,hit,ok⟩ := unpack ok
      cases hd : e.decision with
      | accepted | raised => rw [hd] at ok; cases ok
      | arguments =>
        rw [hd] at ok
        obtain ⟨_,checked,ok⟩ := unpack ok
        cases ok; exact .array (invoke_iff.mp hit) hd (Nat.eq_of_beq_eq_true (guarded checked))
    | descriptor =>
      rw [step] at ok
      obtain ⟨⟨r,d⟩,hit,ok⟩ := unpack ok
      obtain ⟨_,checked,ok⟩ := unpack ok
      cases ok
      have eq : r = 0 := Nat.eq_of_beq_eq_true (guarded checked)
      subst r
      exact .descriptor hit
  · intro ok
    cases ok with
    | change hit | revoke hit => rw [step]; exact repack hit rfl
    | throws hit decision realm =>
      rw [step]; refine repack (invoke_iff.mpr hit) ?_
      rw [decision,realm]; rename_i _ c _; cases c <;> rfl
    | perform hit decision =>
      rw [step]; refine repack (invoke_iff.mpr hit) ?_
      rw [decision]; rfl
    | array hit decision realm =>
      rw [step]; refine repack (invoke_iff.mpr hit) ?_
      rw [decision,realm]; rfl
    | descriptor hit => rw [step]; exact repack hit rfl

def execute : World → List Command → Option Action
  | s,[] => some ([],s)
  | s,c :: rest => do
    let (es,t) ← step s c
    let (tail,out) ← execute t rest
    return (es ++ tail,out)

inductive Ran : World → List Command → Action → Prop where
  | done : Ran s [] ([],s)
  | more : Step s c (es,t) → Ran t cs (tail,out) → Ran s (c :: cs) (es ++ tail,out)

theorem execute_iff {s cs out} : execute s cs = some out ↔ Ran s cs out := by
  constructor
  · intro ok
    induction cs generalizing s out with
    | nil => cases ok; exact .done
    | cons c rest ih =>
      rw [execute] at ok
      obtain ⟨⟨es,t⟩,ran,ok⟩ := unpack ok
      obtain ⟨⟨tail,r⟩,done,ok⟩ := unpack ok
      cases ok
      exact .more (step_iff.mp ran) (ih done)
  · intro ran
    induction ran with
    | done => rfl
    | more step' _ ih =>
      rw [execute]
      refine repack (step_iff.mpr step') ?_
      exact repack ih rfl

theorem Ran.unique {s cs a b} (left : Ran s cs a) (right : Ran s cs b) :
    a = b := Option.some.inj ((execute_iff.mpr left).symm.trans (execute_iff.mpr right))
end JsProof.Test262.ProxyOrigin
