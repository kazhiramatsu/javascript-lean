import Test262FunctionOriginWorld
import Test262ProtoRealmRun

/-!
Execute all declarations, writes, invocations and resumptions in order.
The assertion operations thread the effect of constructing a fresh
instance, including writes visible only inside another realm.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Event where
  | parent (actual : Link)
  | instanceOf (parent : Link) (realm : RealmId) (kind : Brand)
  | counter (realm : RealmId) (n : Nat)
  deriving Repr

abbrev Action := List Event × World

def step (h : World) : Command → Option Action
  | .declare x q => do return ([],← h.declare x q)
  | .replace x v => do return ([],← h.replace x v)
  | .begin x => do return ([],← h.begin x)
  | .invoke x f => do return ([],← h.invoke x f)
  | .resume x => do return ([],← h.resume x)
  | .parent x own rhs => do
    let parent ← h.parent x own
    let target ← h.expected rhs
    guard (decide (parent = target))
    return ([.parent parent],h)
  | .instanceOf x fresh realm kind => do
    let (p,counters) ← h.instance x fresh
    let r ← h.realm realm
    guard (p.reaches r kind)
    return ([.instanceOf p r kind],{h with counters})
  | .counter x n => do
    let r ← h.realm x
    let actual ← counter r h.counters
    guard (actual == n)
    return ([.counter r n],h)

inductive Step (h : World) : Command → Action → Prop where
  | declare : h.declare x q = some t → Step h (.declare x q) ([],t)
  | replace : h.replace x v = some t → Step h (.replace x v) ([],t)
  | begin : h.begin x = some t → Step h (.begin x) ([],t)
  | invoke : h.invoke x f = some t → Step h (.invoke x f) ([],t)
  | resume : h.resume x = some t → Step h (.resume x) ([],t)
  | parent : h.parent x own = some p → h.expected rhs = some p →
    Step h (.parent x own rhs) ([.parent p],h)
  | instanceOf {p : Link} :
    h.instance x fresh = some (p,counters) → h.realm realm = some r →
    p.reaches r kind = true →
    Step h (.instanceOf x fresh realm kind) ([.instanceOf p r kind],{h with counters})
  | counter : h.realm x = some r → FunctionOrigin.counter r h.counters = some n →
    Step h (.counter x n) ([.counter r n],h)

theorem check_guard {b : Bool} (ok : b = true) : (guard b : Option Unit) = some () := by
  cases ok; rfl

theorem step_iff {h c out} : step h c = some out ↔ Step h c out := by
  constructor
  · intro ok
    cases c with
    | declare =>
      rw [step] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .declare hit
    | replace =>
      rw [step] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .replace hit
    | begin =>
      rw [step] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .begin hit
    | invoke =>
      rw [step] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .invoke hit
    | resume =>
      rw [step] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .resume hit
    | parent =>
      rw [step] at ok
      obtain ⟨p,read,ok⟩ := unpack ok
      obtain ⟨q,target,ok⟩ := unpack ok
      obtain ⟨_,same,final⟩ := unpack ok
      cases final
      have eq : p = q := of_decide_eq_true (guarded same)
      subst q
      exact .parent read target
    | instanceOf =>
      rw [step] at ok
      obtain ⟨⟨p,s⟩,built,ok⟩ := unpack ok
      obtain ⟨r,realm,ok⟩ := unpack ok
      obtain ⟨_,inherited,ok⟩ := unpack ok
      cases ok
      exact .instanceOf built realm (guarded inherited)
    | counter x n =>
      rw [step] at ok
      obtain ⟨r,realm,ok⟩ := unpack ok
      obtain ⟨k,count,ok⟩ := unpack ok
      obtain ⟨_,same,final⟩ := unpack ok
      cases final
      have eq : k = n := Nat.eq_of_beq_eq_true (guarded same)
      subst k
      exact .counter realm count
  · intro ok
    cases ok with
    | declare hit | replace hit | begin hit | invoke hit | resume hit =>
      rw [step]; exact repack hit rfl
    | parent found target =>
      rw [step]
      refine repack found ?_
      refine repack target ?_
      exact repack (ProtoRealm.guard_same _) rfl
    | instanceOf built realm checked =>
      rw [step]
      refine repack built ?_
      refine repack realm ?_
      exact repack (check_guard checked) rfl
    | counter realm count =>
      rw [step]
      refine repack realm ?_
      refine repack count ?_
      exact repack (check_guard (Nat.beq_refl _)) rfl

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
end JsProof.Test262.FunctionOrigin
