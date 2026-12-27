import Test262AsyncFactoryObject
import Test262AsyncFactoryDynamic

/-!
The shared metadata evaluator handles reads, SameValue, instanceof,
assert.throws and property probes. The additional instructions create
async functions or inspect the entire chain for a missing prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFactory
open GeneratorMeta (World Helpers Command Term Probe V key flag num tag unpack)
open Values (Datum)
open AsyncConstruct (Entry)

inductive Destination where
  | define (name : String)
  | assign (name : String)
  | discard
  deriving Repr, Lean.ToExpr

def Destination.bind (h : World) (v : V) : Destination → Option World
  | .define name => h.bind name v
  | .assign name => h.assign name v
  | .discard => some h

inductive Change where
  | define (name : String) (args : List String)
  | viaLiteral (name : String)
  | viaPrototype
  | build (dst : Destination) (entry : Entry) (args : List Datum)
  | extend (prototype : Bool) (value : Datum)
  deriving Repr, Lean.ToExpr

def Change.run (h : World) : Change → Option World
  | .define name args =>
    let (id,t) := allocate h base name args.length
    t.bind name (.object id)
  | .viaLiteral name => literal h name
  | .viaPrototype => do
    let (id,t) := allocate h base "" 0
    t.bind "AsyncFunctionPrototype" (← t.parent id)
  | .build dst op args => do
    let (id,t) ← create h op args
    dst.bind t (.object id)
  | .extend prototype value => AsyncFactory.extend h prototype (.primitive value)

inductive Query where
  | missing (localName : String)
  | fixed
  deriving Repr, Lean.ToExpr

inductive Event where
  | core (e : GeneratorMeta.Event)
  | absent (id : Nat)
  | retained (id : Nat) (d : Objects.Descriptor)
  deriving Repr

/-- Read the complete chain when an assertion expects undefined.
    verifyNotConfigurable performs an attempted deletion and then
    checks that the own property survived. -/
def Query.run (h : World) : Query → Option (Event × World)
  | .missing name => do
    let .object id ← h.read name | none
    let (.normal (.primitive .undef),t) ←
      Objects.get GeneratorMeta.poisonCall h.heap id (key "prototype") (.object id) 12 | none
    pure (.absent id,{h with heap := t})
  | .fixed => do
    guard (h.helpers == .property)
    let .object id ← h.read "AsyncFunction" | none
    let o ← h.heap.node id
    let d ← o.own (key "prototype")
    guard (!d.configurable)
    let t ← GeneratorMeta.deleteCheck h.heap id (key "prototype") false
    pure (.retained id d,{h with heap := t})

theorem not_configurable :
    ∃ h, literal (initial .property) "foo" = some h ∧
    Query.run h .fixed = some (.retained ctor (.data (.object base) false false false),h) :=
  ⟨_,rfl,rfl⟩

inductive Instruction where
  | core (op : Command)
  | change (work : Change)
  | query (test : Query)
  deriving Repr, Lean.ToExpr

def Instruction.observes : Instruction → Bool
  | .core c => c.observes
  | .change _ => false
  | .query _ => true

def Instruction.property : Instruction → Bool
  | .core (.verify ..) | .query .fixed => true
  | _ => false

def Instruction.dynamic : Instruction → Bool
  | .change (.build ..) => true
  | _ => false

abbrev Outcome := List Event × World

def step (s : World) : Instruction → Option Outcome
  | .core c => do
    let (es,t) ← GeneratorMeta.step s c
    pure (es.map Event.core,t)
  | .change c => do pure ([],← c.run s)
  | .query q => do
    let (e,t) ← q.run s
    pure ([e],t)

inductive Step : World → Instruction → Outcome → Prop where
  | core : GeneratorMeta.Step s c (es,t) → Step s (.core c) (es.map Event.core,t)
  | change {c : Change} : c.run s = some t → Step s (.change c) ([],t)
  | query {q : Query} : q.run s = some (e,t) → Step s (.query q) ([e],t)

theorem step_iff {s c out} : step s c = some out ↔ Step s c out := by
  constructor
  · intro h
    cases c with
    | core =>
      obtain ⟨⟨es,t⟩,ok,h⟩ := unpack h
      cases h
      exact .core (GeneratorMeta.step_iff.mp ok)
    | change =>
      obtain ⟨_,ok,h⟩ := unpack h
      cases h
      exact .change ok
    | query =>
      obtain ⟨⟨e,t⟩,ok,h⟩ := unpack h
      cases h
      exact .query ok
  · intro fact
    cases fact with
    | core h => rw [step,GeneratorMeta.step_iff.mpr h]; rfl
    | change h => rw [step,h]; rfl
    | query h => rw [step,h];rfl

theorem Step.count {s c es t} (h : Step s c (es,t)) :
    es.length = if c.observes then 1 else 0 := by
  cases h with
  | core step => rw [List.length_map]; exact step.count
  | _ => rfl

def execute (s : World) : List Instruction → Option Outcome
  | [] => some ([],s)
  | c::cs => do
    let (es,t) ← step s c
    let (events,u) ← execute t cs
    pure (es ++ events,u)

inductive Ran : World → List Instruction → Outcome → Prop where
  | done : Ran s [] ([],s)
  | next : Step s c (head,t) → Ran t cs (tail,u) → Ran s (c::cs) (head++tail,u)

theorem execute_iff {s cs out} : execute s cs = some out ↔ Ran s cs out := by
  constructor
  · intro h
    induction cs generalizing s out with
    | nil => cases h; exact .done
    | cons c cs ih =>
      obtain ⟨⟨head,t⟩,first,h⟩ := unpack h
      obtain ⟨⟨tail,u⟩,rest,h⟩ := unpack h
      cases h
      exact .next (step_iff.mp first) (ih rest)
  · intro h
    induction h with
    | done => rfl
    | next first _ ih =>
      rw [execute,step_iff.mpr first]
      change (execute _ _ >>= _) = _
      rw [ih]; rfl

theorem Ran.count {s cs events t} (h : Ran s cs (events,t)) :
    events.length = (cs.filter Instruction.observes).length := by
  suffices ∀ {out}, Ran s cs out →
      out.1.length = (cs.filter Instruction.observes).length from this h
  clear h
  intro out steps
  induction steps with
  | done => rfl
  | @next _ c head _ _ tail _ first _ ih =>
    change (head ++ tail).length = _
    change tail.length = _ at ih
    rw [List.length_append,first.count,ih,List.filter_cons]
    cases c.observes with
    | false => exact Nat.zero_add _
    | true => exact Nat.add_comm 1 _

end JsProof.Test262.AsyncFactory
