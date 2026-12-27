import Test262ProxyCreateInspect

/-!
Each accepted TypeError assertion records a source-level operation with an
explicit exceptional completion. Verification helper actions leave their heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def evaluate (s : World) : Expression → Option Transition
  | .inspect k r => do return (.ok (← s.inspect r k),s)
  | .read r k => read s r k
  | .invoke r construct => invoke s r construct
  | .order r xs i j => do return (.ok (← s.order r xs i j),s)
  | .create c => do
    let .error fail ← create s c | none
    return (.error fail,s)

inductive Event where
  | same (actual : V)
  | truth
  | thrown (why : Failure)
  | verified (id : ObjectId) (k : Key) (old : Descriptor)
  deriving Repr

def observe : Reply → Expect → Option Event
  | .ok v,.same x => if v = x then some (.same v) else none
  | .ok v,.truth => if v = flag true then some .truth else none
  | .error f,.typeError => some (.thrown f)
  | _,_ => none

inductive Observed : Reply → Expect → Event → Prop where
  | same : Observed (.ok v) (.same v) (.same v)
  | truth : Observed (.ok (flag true)) .truth .truth
  | typeError : Observed (.error f) .typeError (.thrown f)

theorem observe_iff {v test ev} : observe v test = some ev ↔ Observed v test ev := by
  constructor
  · intro ok
    cases v with
    | ok x =>
      cases test with
      | same y =>
        rw [observe] at ok
        by_cases h : x = y
        · subst y; rw [ite_eq_left rfl] at ok; cases ok; exact .same
        · rw [ite_eq_right h] at ok; cases ok
      | truth =>
        by_cases h : x = flag true
        · subst x; cases ok; exact .truth
        · rw [observe,ite_eq_right h] at ok; cases ok
      | typeError => cases ok
    | error => cases test <;> cases ok; exact .typeError
  · intro observed
    cases observed with
    | same => rw [observe,ite_eq_left rfl]
    | truth | typeError => rfl

abbrev Action := List Event × World

def step (s : World) : Command → Option Action
  | .declare x init => do return ([],← declare s x init)
  | .invoke r => do
    let (.ok _,t) ← invoke s r false | none
    return ([],t)
  | .observe e test => do
    let (reply,t) ← evaluate s e
    let ev ← observe reply test
    return ([ev],t)
  | .verify r k q => do
    let (i,d,t) ← verify s r k q
    return ([.verified i k d],t)

inductive Step (s : World) : Command → Action → Prop where
  | declare : ProxyCreate.declare s x init = some t → Step s (.declare x init) ([],t)
  | invoke : ProxyCreate.invoke s r false = some (.ok v,t) → Step s (.invoke r) ([],t)
  | observe : evaluate s e = some (v,t) → Observed v test event → Step s (.observe e test) ([event],t)
  | verify : ProxyCreate.verify s r k q = some (i,d,t) → Step s (.verify r k q) ([.verified i k d],t)

theorem step_iff {s c out} : step s c = some out ↔ Step s c out := by
  constructor
  · intro ok
    cases c with
    | declare =>
      rw [step] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .declare hit
    | invoke =>
      rw [step] at ok
      obtain ⟨⟨reply,t⟩,hit,ok⟩ := unpack ok
      cases reply with
      | ok v => cases ok; exact .invoke hit
      | error => cases ok
    | observe =>
      rw [step] at ok
      obtain ⟨⟨result,t⟩,ran,ok⟩ := unpack ok
      obtain ⟨ev,seen,ok⟩ := unpack ok
      cases ok; exact .observe ran (observe_iff.mp seen)
    | verify =>
      rw [step] at ok
      obtain ⟨⟨i,d,t⟩,hit,ok⟩ := unpack ok
      cases ok; exact .verify hit
  · intro ran
    cases ran with
    | declare hit | invoke hit | verify hit => rw [step]; exact repack hit rfl
    | observe seen known =>
      rw [step]
      refine repack seen ?_
      exact repack (observe_iff.mpr known) rfl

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
end JsProof.Test262.ProxyCreate
