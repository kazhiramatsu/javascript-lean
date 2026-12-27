import Test262YieldSpreadProof

/-!
Every successful Script launches its source-selected function, resumes the generator through to the outer yield, and checks at least one assertion. The relation records the exact argument, intermediate result, and state of each request in order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldSpread
open Values Objects

abbrev Action := List Event × State

def step (s : State) : Command → Option Action
  | .next target input => do
    let (v,d) ← input.eval s
    let r ← next s.body d s.count s.status v
    let (i,t) := s.record r
    let out ← target.keep t i
    return ([.next v i r.segment.value r.segment.done],out)
  | .alias x t => do
    let v ← t.eval s
    return ([],← s.assign true x v)
  | .test t => do return ([← t.check s],s)

inductive Step (s : State) : Command → Action → Prop where
  | next {target : Driver} {input : Input} {v d r out} :
    input.eval s = some (v,d) → Tick s.body d s.count s.status v r →
    target.keep (s.record r).2 (s.record r).1 = some out →
    Step s (.next target input) ([.next v (s.record r).1 r.segment.value r.segment.done],out)
  | alias {t : Term} : t.eval s = some v → s.assign true x v = some out →
    Step s (.alias x t) ([],out)
  | test : Verified s t ev → Step s (.test t) ([ev],s)

theorem step_sound {s c out} (ok : step s c = some out) : Step s c out := by
  cases c with
  | next =>
    rw [step] at ok
    obtain ⟨⟨v,d⟩,read,ok⟩ := unpack ok
    obtain ⟨r,ran,ok⟩ := unpack ok
    obtain ⟨t,kept,ok⟩ := unpack ok
    cases ok
    exact .next read (tick_iff.mp ran) kept
  | alias =>
    rw [step] at ok
    obtain ⟨v,read,ok⟩ := unpack ok
    obtain ⟨t,write,ok⟩ := unpack ok
    cases ok
    exact .alias read write
  | test =>
    rw [step] at ok
    obtain ⟨ev,hit,ok⟩ := unpack ok
    cases ok
    exact .test (verified hit)

def execute : State → List Command → Option Action
  | s,[] => some ([],s)
  | s,c :: cs => do
    let (es,t) ← step s c
    let (rest,r) ← execute t cs
    return (es ++ rest,r)

inductive Ran : State → List Command → Action → Prop where
  | done : Ran s [] ([],s)
  | more : Step s c (es,t) → Ran t cs (rest,r) → Ran s (c :: cs) (es ++ rest,r)

theorem execute_sound {s cs out} (ok : execute s cs = some out) : Ran s cs out := by
  induction cs generalizing s out with
  | nil => cases ok; exact .done
  | cons c cs ih =>
    rw [execute] at ok
    obtain ⟨⟨es,t⟩,hit,ok⟩ := unpack ok
    obtain ⟨⟨rest,r⟩,ran,ok⟩ := unpack ok
    cases ok
    exact .more (step_sound hit) (ih ran)

def Event.assertion : Event → Bool
  | .next .. => false
  | _ => true

def Status.reached : Status → Bool
  | .sent | .done => true
  | _ => false

def Program.run (p : Program) : Option Action := do
  let ready ← p.prepare
  let before ← pre ready p.before
  let started ← ready.launch
  let (events,final) ← execute started p.commands
  guard (final.status.reached && events.any Event.assertion)
  return (before ++ events,final)

def Program.check (p : Program) : Bool := p.run.isSome

def Evaluated (p : Program) (out : Action) : Prop :=
  ∃ ready earlier started events final, p.prepare = some ready ∧
    CheckedBefore ready p.before earlier ∧ Launched ready started ∧
    Ran started p.commands (events,final) ∧ final.status.reached = true ∧
    events.any Event.assertion = true ∧ out = (earlier ++ events,final)

theorem run_sound {p out} (ok : Program.run p = some out) : Evaluated p out := by
  rw [Program.run] at ok
  obtain ⟨ready,init,ok⟩ := unpack ok
  obtain ⟨before,checked,ok⟩ := unpack ok
  obtain ⟨started,call,ok⟩ := unpack ok
  obtain ⟨⟨events,final⟩,ran,ok⟩ := unpack ok
  obtain ⟨_,good,ok⟩ := unpack ok
  cases ok
  have both := allowed good
  rw [Bool.and_eq_true] at both
  exact ⟨ready,before,started,events,final,init,checked_before checked,launched call,
    execute_sound ran,both.1,both.2,rfl⟩

theorem success {p : Program} (ok : p.check = true) : ∃ out, Evaluated p out := by
  rw [Program.check] at ok
  cases ran : p.run with
  | none => rw [ran] at ok; cases ok
  | some out => exact ⟨out,run_sound ran⟩

def Program.usesCompare (p : Program) : Bool :=
  p.commands.any fun cmd => match cmd with
    | .test (.compareArray ..) => true
    | _ => false

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.valid = true ∧ ∃ out, Evaluated p out

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,parsed read,success ok⟩
end JsProof.Test262.YieldSpread
