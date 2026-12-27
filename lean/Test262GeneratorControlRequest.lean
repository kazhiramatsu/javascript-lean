import Test262GeneratorControlMemory

/-!
Start, suspended and completed states of one synchronous generator. While the chosen flow runs, a nested request targeting its active receiver is a TypeError. Only a yielded or normal result allocates an iterator result object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorControl
open Values Objects

inductive Status where
  | start
  | suspended (resume : Request → Flow Op)
  | completed

structure State where
  memory : Memory
  status : Status := .start

inductive Output where
  | answer (id : ObjectId) (value : V) (done : Bool)
  | thrown (reason : V)
  deriving Repr

structure Observation where
  request : Request
  output : Output
  effects : Events Op
  deriving Repr

def Status.continueWith (body : Block) (q : Request) : Status → Flow Op
  | .start =>
    match q.method with
    | .next => body.compile []
    | _ => .stop (injected q)
  | .suspended k => k q
  | .completed => .stop (injected q)

def resultObject (value : V) (done : Bool) : Object :=
  {properties := [(key "value",.fresh value),(key "done",.fresh (.primitive (.flag done)))]}

def answer (h : Memory) (status : Status) (value : V) (done : Bool) : Output × State :=
  let (i,t) := h.object (resultObject value done)
  (.answer i value done,⟨t,status⟩)

def settle (h : Memory) : End Op → Output × State
  | .suspended v k => answer h (.suspended k) v false
  | .stopped .normal => answer h .completed .undef true
  | .stopped (.returned v) => answer h .completed v true
  | .stopped (.thrown e) => (.thrown e,⟨h,.completed⟩)

def observe (q : Request) (r : Receipt Op Memory) : Observation × State :=
  let (result,t) := settle r.state r.outcome
  (⟨q,result,r.events⟩,t)

def Send.invoke (s : State) (msg : Send) : Option (Observation × State) := do
  guard (s.memory.sameGenerator [] msg.target)
  let (v,h) ← msg.input.eval s.memory []
  let q : Request := ⟨msg.method,v⟩
  let r ← drive host (s.status.continueWith h.body q) h
  return observe q r

def Invoked (s : State) (msg : Send) (result : Observation × State) : Prop :=
  s.memory.sameGenerator [] msg.target = true ∧
    ∃ v h r, msg.input.eval s.memory [] = some (v,h) ∧
      Trace host (s.status.continueWith h.body ⟨msg.method,v⟩) h r ∧
      result = observe ⟨msg.method,v⟩ r

theorem allowed {b : Bool} {u : Unit} (ok : (guard b : Option Unit) = some u) :
    b = true := by
  cases b with
  | true => rfl
  | false => cases ok

theorem entrust {b : Bool} (yes : b = true) : (guard b : Option Unit) = some () := by
  cases yes; rfl

theorem invoked_iff {s msg out} : Send.invoke s msg = some out ↔ Invoked s msg out := by
  constructor
  · intro ok
    rw [Send.invoke] at ok
    obtain ⟨_,same,ok⟩ := YieldDelegate.unpack ok
    obtain ⟨⟨v,h⟩,eval,ok⟩ := YieldDelegate.unpack ok
    obtain ⟨r,ran,ok⟩ := YieldDelegate.unpack ok
    cases ok
    exact ⟨allowed same,v,h,r,eval,drive_sound ran,rfl⟩
  · rintro ⟨same,v,h,r,eval,ran,rfl⟩
    rw [Send.invoke]
    refine repack (entrust same) ?_
    refine repack eval ?_
    exact repack ran.run rfl

def Target.apply (s : State) : Target → Output → Option State
  | .ignore,.answer .. => some s
  | .save _ x project,.answer i v _ => do
    let h ← s.memory.set x (if project then v else .object i)
    return {s with memory := h}
  | .check ctor,.thrown e => do
    guard (s.memory.caught e ctor)
    return s
  | _,_ => none

inductive Accepted (s : State) : Target → Output → State → Prop where
  | ignore : Accepted s .ignore (.answer i v done) s
  | save {project : Bool} :
    s.memory.set x (if project then v else .object i) = some t →
    Accepted s (.save declare x project) (.answer i v done) {s with memory := t}
  | caught : s.memory.caught e ctor = true → Accepted s (.check ctor) (.thrown e) s

theorem accepted_iff {s target output t} :
    Target.apply s target output = some t ↔ Accepted s target output t := by
  constructor
  · intro ok
    cases target with
    | ignore => cases output <;> cases ok; exact .ignore
    | save =>
      cases output with
      | thrown => cases ok
      | answer =>
        rw [Target.apply] at ok
        obtain ⟨h,saved,ok⟩ := YieldDelegate.unpack ok
        cases ok
        exact .save saved
    | check =>
      cases output with
      | answer => cases ok
      | thrown =>
        rw [Target.apply] at ok
        obtain ⟨_,hit,ok⟩ := YieldDelegate.unpack ok
        cases ok
        exact .caught (allowed hit)
  · intro ran
    cases ran with
    | ignore => rfl
    | save saved => rw [Target.apply]; exact repack saved rfl
    | caught hit => rw [Target.apply]; exact repack (entrust hit) rfl
end JsProof.Test262.GeneratorControl
