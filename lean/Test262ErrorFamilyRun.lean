import Test262ErrorFamilyProbe

/-!
The execution relation records the full order of declarations, writes,
construction and assertions. Successful probes preserve their after-state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ErrorFamily
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Event where
  | same (a b : V)
  | truth (v : V)
  | verified (i : ObjectId) (k : Key) (before : Descriptor)
  deriving Repr

abbrev Action := List Event × World

def step (s : World) : Command → Option Action
  | .extend x f => do return ([],← s.extend x f)
  | .declare x e => do
    let (v,t) ← e.eval s
    return ([],← t.bind x v)
  | .customize x v => do return ([],← s.customize x v)
  | .invoke e => do
    let (_,t) ← e.eval s
    return ([],t)
  | .same a b => do
    let (x,t) ← a.eval s
    let (y,u) ← b.eval t
    guard (Properties.same x y)
    return ([.same x y],u)
  | .truth a => do
    let (x,t) ← a.eval s
    guard (Properties.same x (flag true))
    return ([.truth x],t)
  | .verify v k q => do
    let (i,d,t) ← s.verify v k q
    return ([.verified i (.string k) d],t)

inductive Step (s : World) : Command → Action → Prop where
  | extend : s.extend x f = some t → Step s (.extend x f) ([],t)
  | declare {e : Term} {t : World} : e.eval s = some (v,t) → t.bind x v = some u →
    Step s (.declare x e) ([],u)
  | customize : s.customize x v = some t → Step s (.customize x v) ([],t)
  | invoke {e : Term} : e.eval s = some (r,t) → Step s (.invoke e) ([],t)
  | same {a b : Term} :
    a.eval s = some (x,t) → b.eval t = some (y,u) → x = y →
    Step s (.same a b) ([.same x y],u)
  | truth {a : Term} :
    a.eval s = some (x,t) → x = flag true →
    Step s (.truth a) ([.truth x],t)
  | verify :
    s.verify v k q = some (i,d,t) → Step s (.verify v k q) ([.verified i (.string k) d],t)

theorem step_iff {s c out} : step s c = some out ↔ Step s c out := by
  constructor
  · intro ok
    cases c with
    | extend =>
      rw [step] at ok
      obtain ⟨t,created,ok⟩ := unpack ok
      cases ok
      exact .extend created
    | declare =>
      rw [step] at ok
      obtain ⟨⟨r,t⟩,ran,ok⟩ := unpack ok
      obtain ⟨u,saved,ok⟩ := unpack ok
      cases ok
      exact .declare ran saved
    | customize =>
      rw [step] at ok
      obtain ⟨t,changed,ok⟩ := unpack ok
      cases ok
      exact .customize changed
    | invoke =>
      rw [step] at ok
      obtain ⟨⟨r,t⟩,ran,ok⟩ := unpack ok
      cases ok
      exact .invoke ran
    | same =>
      rw [step] at ok
      obtain ⟨⟨x,t⟩,left,ok⟩ := unpack ok
      obtain ⟨⟨y,u⟩,right,ok⟩ := unpack ok
      obtain ⟨_,equal,ok⟩ := unpack ok
      cases ok
      exact .same left right ((Properties.same_iff _ _).mp (guarded equal))
    | truth =>
      rw [step] at ok
      obtain ⟨⟨x,t⟩,ran,ok⟩ := unpack ok
      obtain ⟨_,valid,ok⟩ := unpack ok
      cases ok
      exact .truth ran ((Properties.same_iff _ _).mp (guarded valid))
    | verify =>
      rw [step] at ok
      obtain ⟨⟨i,d,t⟩,ran,ok⟩ := unpack ok
      cases ok
      exact .verify ran
  · intro ran
    cases ran with
    | declare a b => rw [step]; refine repack a ?_; exact repack b rfl
    | extend a | customize a | invoke a | verify a => rw [step]; exact repack a rfl
    | same a b c =>
      rw [step]
      refine repack a ?_
      refine repack b ?_
      exact repack (GeneratorMeta.entrust ((Properties.same_iff _ _).mpr c)) rfl
    | truth a b =>
      rw [step]
      refine repack a ?_
      exact repack (GeneratorMeta.entrust ((Properties.same_iff _ _).mpr b)) rfl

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
end JsProof.Test262.ErrorFamily
