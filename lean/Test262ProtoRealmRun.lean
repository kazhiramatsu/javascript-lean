import Test262ProtoRealmBinding

/-!
Each result is bound before its assertion. The assertion reads exactly
that binding and resolves the expected prototype independently. Both
successful and failed comparisons use ordinary reference identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProtoRealm
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
structure Event where
  actorName : String
  destination : String
  actor : Actor
  product : Product
  deriving Repr

abbrev Action := List Event × World

def step (h : World) : Command → Option Action
  | .realm x l => do return ([],← h.start x l)
  | .actor x l r => do return ([],← h.install x l r)
  | .aux x l item => do return ([],← h.aux x l item)
  | .assign x v => do
    let a ← h.newTarget x
    return ([],h.changed a (v.value h.next))
  | .compare dest x op c observed expect => do
    let a ← h.newTarget c
    let p ← h.plan op
    let r := construct a h.next p
    let t ← h.bind dest x r
    guard (decide (x = observed))
    let expected ← t.expected expect
    guard (decide (r.parent = expected))
    return ([⟨c,x,a,r⟩],t)

inductive Step (h : World) : Command → Action → Prop where
  | realm : h.start x l = some t → Step h (.realm x l) ([],t)
  | actor : h.install x l r = some t → Step h (.actor x l r) ([],t)
  | aux : h.aux x l item = some t → Step h (.aux x l item) ([],t)
  | assign {a : Actor} {v : Input} : h.newTarget x = some a →
    (∀ call, Set call a.heap 0 (key "prototype") (v.value h.next) (.object 0) 1
      (.normal true,(a.update (v.value h.next)).heap)) →
    Step h (.assign x v) ([],h.changed a (v.value h.next))
  | compare {t : World} {r : Product} :
    h.newTarget c = some a →
    h.plan op = some p →
    Constructed a h.next p r →
    h.bind dest x r = some t →
    t.get x = some (.product r) →
    t.expected expect = some r.parent →
    Step h (.compare dest x op c x expect) ([⟨c,x,a,r⟩],t)

theorem guard_same {α : Type} [DecidableEq α] (x : α) :
    (guard (decide (x = x)) : Option Unit) = some () := by
  rw [decide_eq_true rfl]
  rfl

theorem step_iff {h c out} : step h c = some out ↔ Step h c out := by
  constructor
  · intro ok
    cases c with
    | realm =>
      rw [step] at ok
      obtain ⟨_,started,ok⟩ := unpack ok
      cases ok
      exact .realm started
    | actor =>
      rw [step] at ok
      obtain ⟨_,installed,ok⟩ := unpack ok
      cases ok
      exact .actor installed
    | aux =>
      rw [step] at ok
      obtain ⟨_,installed,ok⟩ := unpack ok
      cases ok
      exact .aux installed
    | assign =>
      rw [step] at ok
      obtain ⟨a,active,ok⟩ := unpack ok
      cases ok
      exact .assign active (update_target a _)
    | compare dest x op c observed expect =>
      rw [step] at ok
      obtain ⟨a,active,ok⟩ := unpack ok
      obtain ⟨p,prepared,ok⟩ := unpack ok
      obtain ⟨t,saved,ok⟩ := unpack ok
      obtain ⟨_,named,ok⟩ := unpack ok
      obtain ⟨expected,request,ok⟩ := unpack ok
      obtain ⟨_,same,ok⟩ := unpack ok
      cases ok
      have nameEq : x = observed := of_decide_eq_true (guarded named)
      have parentEq : (construct a h.next p).parent = expected :=
        of_decide_eq_true (guarded same)
      subst observed
      subst expected
      exact .compare active prepared constructed saved (bound saved).1 request
  · intro ok
    cases ok with
    | realm hit | actor hit | aux hit | assign hit _ =>
      rw [step]
      exact repack hit rfl
    | compare active prepared made saved _ expected =>
      cases (plain_iff.mpr made).symm
      rw [step]
      refine repack active ?_
      refine repack prepared ?_
      refine repack saved ?_
      refine repack (guard_same _) ?_
      refine repack expected ?_
      exact repack (guard_same _) rfl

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
end JsProof.Test262.ProtoRealm
