import Test262GeneratorControlRequest
import Test262GeneratorControlRead
import Test262PropertyHelper

/-!
A successful Script has a complete driver derivation, with an exact effect trace at every observed generator boundary. A skipped request, uncaught exception or failed assertion prevents success.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorControl
open Values Objects

inductive Event where
  | same (a b : V)
  | request (target : Target) (o : Observation)
  deriving Repr

def Event.isRequest : Event → Bool
  | .request .. => true
  | _ => false

def Event.isAssertion : Event → Bool
  | .same .. | .request (.check _) _ => true
  | _ => false

abbrev Action := List Event × State

def step (s : State) : Command → Option Action
  | .ctor _ | .generator .. | .reserve _ => some ([],s)
  | .set _ x init => do
    let (v,h) ← init.eval s.memory
    let t ← h.set x v
    return ([],{s with memory := t})
  | .ask target msg => do
    let (o,r) ← msg.invoke s
    let t ← target.apply r o.output
    return ([.request target o],t)
  | .same a b => do
    let x ← a.eval s.memory
    let y ← b.eval s.memory
    guard (Test262.Properties.same x y)
    return ([.same x y],s)

inductive Step (s : State) : Command → Action → Prop where
  | ctor : Step s (.ctor x) ([],s)
  | generator : Step s (.generator name body) ([],s)
  | reserve : Step s (.reserve names) ([],s)
  | set {init : Initial} {h : Memory} :
      init.eval s.memory = some (v,h) → h.set x v = some t →
      Step s (.set decl x init) ([],{s with memory := t})
  | request {o : Observation} : Invoked s msg (o,r) → Accepted r target o.output t →
      Step s (.ask target msg) ([.request target o],t)
  | same {a b : Term} : a.eval s.memory = some x → b.eval s.memory = some y → x = y →
      Step s (.same a b) ([.same x y],s)

theorem step_iff {s c out} : step s c = some out ↔ Step s c out := by
  constructor
  · intro ok
    cases c with
    | ctor => cases ok; exact .ctor
    | generator => cases ok; exact .generator
    | reserve => cases ok; exact .reserve
    | set =>
      rw [step] at ok
      obtain ⟨⟨v,h⟩,read,ok⟩ := YieldDelegate.unpack ok
      obtain ⟨t,saved,ok⟩ := YieldDelegate.unpack ok
      cases ok
      exact .set read saved
    | ask =>
      rw [step] at ok
      obtain ⟨⟨o,r⟩,ran,ok⟩ := YieldDelegate.unpack ok
      obtain ⟨t,accepted,ok⟩ := YieldDelegate.unpack ok
      cases ok
      exact .request (invoked_iff.mp ran) (accepted_iff.mp accepted)
    | same =>
      rw [step] at ok
      obtain ⟨x,left,ok⟩ := YieldDelegate.unpack ok
      obtain ⟨y,right,ok⟩ := YieldDelegate.unpack ok
      obtain ⟨_,hit,ok⟩ := YieldDelegate.unpack ok
      cases ok
      exact .same left right ((Test262.Properties.same_iff x y).mp (allowed hit))
  · intro ran
    cases ran with
    | ctor | generator | reserve => rfl
    | set read saved =>
      rw [step]
      refine repack read ?_
      exact repack saved rfl
    | request called accepted =>
      rw [step]
      refine repack (invoked_iff.mpr called) ?_
      exact repack (accepted_iff.mpr accepted) rfl
    | same left right eq =>
      rw [step]
      refine repack left ?_
      refine repack right ?_
      exact repack (entrust ((Test262.Properties.same_iff _ _).mpr eq)) rfl

def execute : State → List Command → Option Action
  | s,[] => some ([],s)
  | s,c :: rest => do
    let (es,t) ← step s c
    let (tail,out) ← execute t rest
    return (es ++ tail,out)

inductive Ran : State → List Command → Action → Prop where
  | done : Ran s [] ([],s)
  | more : Step s c (es,t) → Ran t cs (tail,out) → Ran s (c :: cs) (es ++ tail,out)

theorem execute_iff {s cs out} : execute s cs = some out ↔ Ran s cs out := by
  constructor
  · intro ok
    induction cs generalizing s out with
    | nil => cases ok; exact .done
    | cons c rest ih =>
      rw [execute] at ok
      obtain ⟨⟨es,t⟩,ran,ok⟩ := YieldDelegate.unpack ok
      obtain ⟨⟨tail,r⟩,done,ok⟩ := YieldDelegate.unpack ok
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

def observed (es : List Event) := es.any Event.isRequest && es.any Event.isAssertion

def Program.run (p : Program) : Option Action := do
  let h ← p.initial
  let out ← execute {memory := h} p.commands
  guard (observed out.1)
  return out

def Program.check (p : Program) : Bool := p.run.isSome

def Program.Success (p : Program) : Prop :=
  ∃ h out, p.initial = some h ∧ Ran {memory := h} p.commands out ∧ observed out.1 = true

theorem run_sound {p out} (ok : Program.run p = some out) :
    ∃ h, p.initial = some h ∧ Ran {memory := h} p.commands out ∧ observed out.1 = true := by
  rw [Program.run] at ok
  obtain ⟨h,prepared,ok⟩ := YieldDelegate.unpack ok
  obtain ⟨r,ran,ok⟩ := YieldDelegate.unpack ok
  obtain ⟨_,seen,ok⟩ := YieldDelegate.unpack ok
  cases ok
  exact ⟨h,prepared,execute_iff.mp ran,allowed seen⟩

theorem check_iff {p : Program} : p.check = true ↔ p.Success := by
  constructor
  · intro ok
    rw [Program.check] at ok
    cases hit : p.run with
    | none => rw [hit] at ok; cases ok
    | some out =>
      obtain ⟨h,ran⟩ := run_sound hit
      exact ⟨h,out,ran⟩
  · rintro ⟨h,out,init,ran,seen⟩
    have yes : p.run = some out := by
      rw [Program.run]
      refine repack init ?_
      refine repack (execute_iff.mpr ran) ?_
      exact repack (entrust seen) rfl
    rw [Program.check,yes]; rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,check_iff.mp ok⟩
end JsProof.Test262.GeneratorControl
