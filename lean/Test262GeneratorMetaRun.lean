import Test262GeneratorMetaProbe

/-!
Each observation has one event. The sequence judgement threads the
resulting realm through later commands, including destructive probes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMeta
open Values Objects

inductive Event where
  | same (a b : V)
  | truth (v : V)
  | thrown (reason : Reason)
  | verified (op : Probe) (i : ObjectId) (k : Key) (before : Descriptor)
  deriving Repr

abbrev Action := List Event × World

def World.define (h : World) (x : String) (star : Bool) (body : Body) : Option World :=
  let (i,t) := if star then h.generator x {body} else h.ordinary x
  t.bind x (.object i)

def World.replace (h : World) (x : String) (d : Datum) : Option World := do
  let .object i ← h.read x | none
  h.change i d

def World.verify (h : World) (e : Term) (k : Key) (q : Probe) :
    Option (ObjectId × Descriptor × World) := do
  let (r,t) ← e.eval h ""
  let .object i := r.value | none
  let (d,u) ← q.run t i k
  return (i,d,u)

def step (s : World) : Command → Option Action
  | .declare x e => do
    let (r,t) ← e.eval s x
    return ([],← t.bind x r.value)
  | .define x star b => do return ([],← s.define x star b)
  | .assign x e => do
    let (r,t) ← e.eval s x
    return ([],← t.assign x r.value)
  | .replaceProto x d => do return ([],← s.replace x d)
  | .invoke e => do
    let (_,t) ← e.eval s ""
    return ([],t)
  | .same a b => do
    let (x,t) ← a.eval s ""
    let (y,u) ← b.eval t ""
    guard (Properties.same x.value y.value)
    return ([.same x.value y.value],u)
  | .truth a => do
    let (x,t) ← a.eval s ""
    guard (Properties.same x.value (flag true))
    return ([.truth x.value],t)
  | .throws q => do
    let r ← q.run s
    return ([.thrown r.reason],r.final)
  | .verify v k q => do
    let (i,d,t) ← s.verify v k q
    return ([.verified q i k d],t)

inductive Step (s : World) : Command → Action → Prop where
  | declare {e : Term} {r : Seen} {t : World} :
    e.eval s x = some (r,t) → t.bind x r.value = some u →
    Step s (.declare x e) ([],u)
  | define : s.define x star b = some t → Step s (.define x star b) ([],t)
  | assign {e : Term} {r : Seen} {t : World} :
    e.eval s x = some (r,t) → t.assign x r.value = some u →
    Step s (.assign x e) ([],u)
  | replace : s.replace x d = some t → Step s (.replaceProto x d) ([],t)
  | invoke {e : Term} : e.eval s "" = some (r,t) → Step s (.invoke e) ([],t)
  | same {a b : Term} {x y : Seen} :
    a.eval s "" = some (x,t) → b.eval t "" = some (y,u) → x.value = y.value →
    Step s (.same a b) ([.same x.value y.value],u)
  | truth {a : Term} {x : Seen} :
    a.eval s "" = some (x,t) → x.value = flag true →
    Step s (.truth a) ([.truth x.value],t)
  | throws {q : Trial} {r : Raised} :
    q.run s = some r → Step s (.throws q) ([.thrown r.reason],r.final)
  | verify :
    s.verify v k q = some (i,d,t) → Step s (.verify v k q) ([.verified q i k d],t)

theorem entrust {b : Bool} (ok : b = true) : (guard b : Option Unit) = some () := by
  cases ok
  rfl

theorem step_iff {s c out} : step s c = some out ↔ Step s c out := by
  constructor
  · intro ok
    cases c with
    | declare =>
      rw [step] at ok
      obtain ⟨⟨r,t⟩,ran,ok⟩ := unpack ok
      obtain ⟨u,saved,ok⟩ := unpack ok
      cases ok
      exact .declare ran saved
    | define =>
      rw [step] at ok
      obtain ⟨t,created,ok⟩ := unpack ok
      cases ok
      exact .define created
    | assign =>
      rw [step] at ok
      obtain ⟨⟨r,t⟩,ran,ok⟩ := unpack ok
      obtain ⟨u,saved,ok⟩ := unpack ok
      cases ok
      exact .assign ran saved
    | replaceProto =>
      rw [step] at ok
      obtain ⟨t,changed,ok⟩ := unpack ok
      cases ok
      exact .replace changed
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
      obtain ⟨_,equal,ok⟩ := unpack ok
      cases ok
      exact .truth ran ((Properties.same_iff _ _).mp (guarded equal))
    | throws =>
      rw [step] at ok
      obtain ⟨r,raised,ok⟩ := unpack ok
      cases ok
      exact .throws raised
    | verify =>
      rw [step] at ok
      obtain ⟨⟨i,d,t⟩,ran,ok⟩ := unpack ok
      cases ok
      exact .verify ran
  · intro ran
    cases ran with
    | declare a b | assign a b => rw [step]; refine repack a ?_; exact repack b rfl
    | define a | replace a | invoke a | throws a | verify a => rw [step]; exact repack a rfl
    | same a b c =>
      rw [step]
      refine repack a ?_
      refine repack b ?_
      exact repack (entrust ((Properties.same_iff _ _).mpr c)) rfl
    | truth a b =>
      rw [step]
      refine repack a ?_
      exact repack (entrust ((Properties.same_iff _ _).mpr b)) rfl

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
end JsProof.Test262.GeneratorMeta
