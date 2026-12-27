import Test262ClassPrivateFieldsOptional

/-!
Each object literal is allocated once. An optional holder binding is
initialized at most once, and subsequent assignments replace it before
the following invocation. Every invocation performs method lookup on
the original receiver. The method body uses the result of that lookup
as the source of the lexical private name.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateFields
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open ClassPrivateMembers (Assertion Observed observe Verified)
open CompoundPrivate (applyCode)

structure State where
  heap : World
  holder : Option ObjectId

def newHolder (h : World) (i : ObjectId) (fresh : Bool) : State :=
  let (target,t) := if fresh then h.allocate {} else (i,h)
  let (box,u) := t.allocate {properties := [(key "c",.fresh (.object target))]}
  ⟨u,some box⟩

def argument (s : State) (a : Address) : Argument → Option (V × World)
  | .instanceC => some (.object a.receiver,s.heap)
  | .holder => s.holder.map fun i => (.object i,s.heap)
  | .fresh =>
    let (obj,t) := s.heap.allocate {}
    some (.object obj,t)
  | .undef => some (.undef,s.heap)
  | .null => some (.primitive .null,s.heap)

def resolve (c : Chain) (h : World) (a : Address) : Option ObjectId := do
  let fn ← Classes.publicMethod h (c.layout.receiver a.receiver a.owner) c.fn
  let code ← Classes.lookup fn h.extra.functions
  return code.owner

def step (c : Chain) (a : Address) (s : State) : Command → Option State
  | .bind decl fresh => do
    guard (decide (decl = s.holder.isNone))
    return newHolder s.heap a.receiver fresh
  | .check arg expect => do
    let owner ← resolve c s.heap a
    guard (decide (owner = a.owner))
    let (v,t) ← argument s a arg
    let out ← access t a c.nested v
    let u ← conclude expect out
    return ⟨u,s.holder⟩

inductive Step (c : Chain) (a : Address) (s : State) : Command → State → Prop where
  | assign {decl fresh} : decl = s.holder.isNone →
      Step c a s (.bind decl fresh) (newHolder s.heap a.receiver fresh)
  | call {arg expect v t out u} :
      resolve c s.heap a = some a.owner → argument s a arg = some (v,t) →
      Access t a c.nested v out → Observes expect out u →
      Step c a s (.check arg expect) ⟨u,s.holder⟩

def runSteps (c : Chain) (a : Address) (s : State) : List Command → Option State
  | [] => some s
  | cmd::rest => (step c a s cmd).bind fun t => runSteps c a t rest

inductive Runs (c : Chain) (a : Address) : State → List Command → State → Prop where
  | done (s) : Runs c a s [] s
  | next {s cmd t rest u} : Step c a s cmd t → Runs c a t rest u → Runs c a s (cmd::rest) u

def Chain.run (c : Chain) : Option World := do
  let (a,h) ← c.layout.start
  let last ← runSteps c a ⟨h,none⟩ c.steps
  return last.heap

def Connected (c : Chain) (t : World) :=
  ∃ a h holder, Ready c.layout a h ∧ Runs c a ⟨h,none⟩ c.steps ⟨t,holder⟩

variable {c : Chain} {a : Address} {s t : State} {h : World} {cmd : Command}
  {cmds : List Command}

theorem holder_value (h : World) (i : ObjectId) (fresh : Bool) :
    ∃ target t box, (if fresh then h.allocate {} else (i,h)) = (target,t) ∧
      (newHolder h i fresh).holder = some box ∧
      t.node box = none ∧
      (newHolder h i fresh).heap.node box =
        some {properties := [(key "c",.fresh (.object target))]} := by
  let pair := if fresh then h.allocate {} else (i,h)
  exact ⟨pair.1,pair.2,pair.2.nodes.length,rfl,rfl,pair.2.allocate_fresh
    {properties := [(key "c",.fresh (.object pair.1))]},pair.2.node_allocate _⟩

theorem step_iff : step c a s cmd = some t ↔ Step c a s cmd t := by
  constructor
  · intro ok
    cases cmd with
    | bind decl fresh =>
      obtain ⟨_,check,last⟩ := unpack ok
      cases last
      exact .assign (of_decide_eq_true (guarded check))
    | check arg expect =>
      obtain ⟨owner,got,ok⟩ := unpack ok
      obtain ⟨_,checked,ok⟩ := unpack ok
      have bound := of_decide_eq_true (guarded checked)
      obtain ⟨⟨v,_⟩,input,ok⟩ := unpack ok
      obtain ⟨_,out,ok⟩ := unpack ok
      obtain ⟨_,observed,last⟩ := unpack ok
      cases last
      rw [bound] at got
      exact .call got input (access_iff.mp out) (conclude_iff.mp observed)
  · intro ok
    cases ok with
    | assign decl => rw [step,decide_eq_true decl];rfl
    | call got input out observed =>
      rw [step]
      exact repack got (repack (by rw [decide_eq_true rfl];rfl) (repack input
        (repack (access_iff.mpr out) (repack (conclude_iff.mpr observed) rfl))))

theorem runs_iff : runSteps c a s cmds = some t ↔ Runs c a s cmds t := by
  induction cmds generalizing s with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done _
    · intro ok;cases ok;rfl
  | cons cmd rest ih =>
    constructor
    · intro ok
      obtain ⟨_,first,next⟩ := unpack ok
      exact .next (step_iff.mp first) (ih.mp next)
    · intro ok;cases ok with
      | next first next => exact repack (step_iff.mpr first) (ih.mpr next)

theorem connected_iff : c.run = some h ↔ Connected c h := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,entry,next⟩ := unpack ok
    obtain ⟨⟨_,_⟩,ran,done⟩ := unpack next
    cases done
    exact ⟨_,_,_,start_iff.mp entry,runs_iff.mp ran⟩
  · rintro ⟨_,_,_,entry,ran⟩
    exact repack (start_iff.mpr entry) (repack (runs_iff.mpr ran) rfl)
end JsProof.Test262.ClassPrivateFields
