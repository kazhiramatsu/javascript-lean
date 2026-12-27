import ObjectArrayCallbackPlan

/-! A callback sees the value read at this position before any of its own
effects, the actual numeric index and the original object. A reduction
carries the prior accumulator as the first argument. A missing accumulator
is initialized by the first present element without a callback. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayCallback

inductive Control where
  | more (progress : Progress)
  | stop (result : Value)
  deriving DecidableEq, Repr

inductive Transition where
  | advance (progress : Progress)
  | finish (result : Completion Value)
  deriving DecidableEq, Repr

def nextStep : Completion Control → Transition
  | .normal (.more s) => .advance s
  | .normal (.stop v) => .finish (.normal v)
  | .throwValue e => .finish (.throwValue e)
  | .typeError => .finish .typeError

structure Event where
  index : Nat
  slot : Completion (Option Value)
  call : Option Invocation
  deriving DecidableEq, Repr

structure Tick (S : Type) where
  event : Event
  result : Completion Control
  heap : Heap S
  deriving DecidableEq, Repr

variable {S : Type}

def Loop.callFor (q : Loop S) (s : Progress) (k : Nat) (x : Value) : Option Invocation :=
  let args := [x,indexValue k,.object q.receiver]
  if q.method.folds then s.accumulator.map
    (fun acc => ⟨q.request.callback,.undef,acc :: args⟩)
  else some ⟨q.request.callback,q.request.extra.getD .undef,args⟩

def Loop.plan (q : Loop S) (s : Progress) (k : Nat) : Completion (Option Value) → Option Invocation
  | .normal (some x) => q.callFor s k x
  | _ => none

def Loop.store (q : Loop S) (h : Heap S) (k : Nat) (v : Value) (s : Progress) :
    Option (Outcome S Control) := do
  let id ← q.target
  (q.ops.create h id k v).map (Outcome.map fun _ => .more s)

def Loop.result (q : Loop S) (h : Heap S) (s : Progress) (k : Nat) (x answer : Value) :
    Option (Outcome S Control) :=
  match q.method with
  | .every => some (.normal (if truth answer then .more s else .stop (boolean false)),h)
  | .someOf => some (.normal (if truth answer then .stop (boolean true) else .more s),h)
  | .find | .findLast => some (.normal (if truth answer then .stop x else .more s),h)
  | .findIndex | .findLastIndex =>
    some (.normal (if truth answer then .stop (indexValue k) else .more s),h)
  | .forEach => some (.normal (.more s),h)
  | .filter =>
    if truth answer then q.store h s.outputIndex x {s with outputIndex := s.outputIndex+1}
    else some (.normal (.more s),h)
  | .map => q.store h k answer s
  | .reduce | .reduceRight => some (.normal (.more {s with accumulator := some answer}),h)

def Loop.present (q : Loop S) (h : Heap S) (s : Progress) (k : Nat) (x : Value) :
    Option (Outcome S Control) :=
  match q.callFor s k x with
  | none => some (.normal (.more {s with accumulator := some x}),h)
  | some call =>
    (q.ops.invoke h call).bind fun out => Outcome.bind out fun answer t => q.result t s k x answer

def Loop.applySlot (q : Loop S) (s : Progress) (k : Nat)
    (slot : Outcome S (Option Value)) : Option (Outcome S Control) :=
  Outcome.bind slot fun value h =>
    match value with
    | none => some (.normal (.more s),h)
    | some x => q.present h s k x

def Loop.probe (q : Loop S) (h : Heap S) (k : Nat) :=
  ArraySearch.probe q.ops.base q.method.probe h q.receiver k

def Loop.tick (q : Loop S) (h : Heap S) (s : Progress) (pos : Nat) : Option (Tick S) :=
  let k := q.window.index pos
  (q.probe h k).bind fun slot =>
    (q.applySlot s k slot).map fun out => ⟨⟨k,slot.1,q.plan s k slot.1⟩,out.1,out.2⟩

variable {q : Loop S} {h t : Heap S} {s : Progress} {k pos : Nat} {x answer e : Value}
  {call : Invocation} {step : Tick S}

theorem ordinary_call (plain : q.method.folds = false) :
    q.callFor s k x = some ⟨q.request.callback,q.request.extra.getD .undef,
      [x,indexValue k,.object q.receiver]⟩ := by rw [Loop.callFor,plain]; rfl

theorem fold_call (fold : q.method.folds = true) (acc : s.accumulator = some answer) :
    q.callFor s k x = some ⟨q.request.callback,.undef,[answer,x,indexValue k,.object q.receiver]⟩ := by
  rw [Loop.callFor,fold,acc]
  rfl

theorem seed (fold : q.method.folds = true) (absent : s.accumulator = none) :
    q.present h s k x = some (.normal (.more {s with accumulator := some x}),h) := by
  rw [Loop.present,Loop.callFor,fold,absent]
  rfl

theorem hole (q : Loop S) (h : Heap S) (s : Progress) (k : Nat) :
    q.applySlot s k (.normal none,h) = some (.normal (.more s),h) ∧
    q.plan s k (.normal none) = none := ⟨rfl,rfl⟩

theorem find_get (visit : q.method.probe = .includes) :
    q.probe h k = ArraySearch.read q.ops.base h q.receiver (Assign.indexKey k) := by
  rw [Loop.probe,visit]
  rfl

theorem probe_failure (q : Loop S) (s : Progress) (k : Nat) (e : Value) (h : Heap S) :
    q.applySlot s k (.throwValue e,h) = some (.throwValue e,h) ∧
    q.plan s k (.throwValue e) = none := ⟨rfl,rfl⟩

theorem callback_throws (planned : q.callFor s k x = some call)
    (failure : q.ops.invoke h call = some (.throwValue e,t)) :
    q.present h s k x = some (.throwValue e,t) := by
  rw [Loop.present,planned]
  dsimp only
  rw [failure]
  rfl

theorem callback_returns (planned : q.callFor s k x = some call)
    (ok : q.ops.invoke h call = some (.normal answer,t)) :
    q.present h s k x = q.result t s k x answer := by
  rw [Loop.present,planned]
  dsimp only
  rw [ok]
  rfl

theorem tick_iff :
    q.tick h s pos = some step ↔
    ∃ slot, q.probe h (q.window.index pos) = some slot ∧
      q.applySlot s (q.window.index pos) slot = some (step.result,step.heap) ∧
      step.event = ⟨q.window.index pos,slot.1,q.plan s (q.window.index pos) slot.1⟩ := by
  constructor
  · intro ok
    obtain ⟨slot,observed,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨result,next⟩,ran,rfl⟩ := Assign.map_some rest
    exact ⟨slot,observed,ran,rfl⟩
  · rintro ⟨slot,observed,ran,ev⟩
    refine Assign.bind_some_iff.mpr ⟨_,observed,?_⟩
    rw [ran]
    exact congrArg some (by rw [← ev])

theorem tick_index (ok : q.tick h s pos = some step) :
    step.event.index = q.window.index pos := by
  obtain ⟨_,_,_,ev⟩ := tick_iff.mp ok
  exact congrArg Event.index ev

end JsProof.Objects.ArrayCallback
