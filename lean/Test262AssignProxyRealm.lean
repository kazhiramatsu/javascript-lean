import ObjectProxyAssign
import Test262AssignProxyRead

/-! A single freshly allocated proxy and its ordinary target. All trap
decisions are taken from parsed handler bodies. The observable counter
and key lists live in the heap across requests. Neither oracle values
nor assertion text participate in the trap implementations. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ProxyAssignments
open Objects Values

structure Binding where
  sourceName : String
  proxy : ObjectId
  target : ObjectId
  handler : ObjectId
  keys : ObjectId
  own : ObjectId
  traps : Methods

structure State where
  binding : Option Binding := none
  receiver : Option ObjectId := none
  result : Option (Option ObjectId) := none
  count : Option Nat := none
  keys : Option (List Key) := none
  log : Option (List Key) := none
  errors : List ObjectId := []
  fresh : Nat := 0
  invalid : Bool := false

abbrev Realm := Heap State
def initial : Realm := ⟨[],{}⟩

private def modify (h : Realm) (f : State → State) : Realm := {h with extra := f h.extra}

private def invalid {A : Type} (h : Realm) : Outcome State A :=
  (.typeError,modify h fun s => {s with invalid := true})

private def thrown {A : Type} (h : Realm) : Outcome State A :=
  let (id,next) := h.allocate {}
  (.throwValue (.object id),modify next fun state => {state with errors := id :: state.errors})

def materialize (h : Realm) : List KeyTerm → List Key × Realm
  | [] => ([],h)
  | .text s :: tail =>
    let (rest,next) := materialize h tail
    (.string s :: rest,next)
  | .symbol :: tail =>
    let (rest,next) := materialize (modify h fun s => {s with fresh := s.fresh + 1}) tail
    (.symbol h.extra.fresh :: rest,next)

def install (h : Realm) (name : String) (entry : Option (Text × Datum)) (traps : Methods) : Realm :=
  let properties := match entry with
    | none => []
    | some (k,v) => [(Key.string k,Descriptor.fresh (.primitive v))]
  let (target,h₁) := h.allocate { properties := properties }
  let (handler,h₂) := h₁.allocate {}
  let (keys,h₃) := h₂.allocate {}
  let (own,h₄) := h₃.allocate {}
  let (id,h₅) := h₄.allocate {}
  modify h₅ fun s => {s with binding := some ⟨name,id,target,handler,keys,own,traps⟩}

def increment (h : Realm) : Option Realm := do
  let n ← h.extra.count
  guard (n < 2^53)
  return modify h fun s => {s with count := some (n+1)}

def returned (h : Realm) : KeyResult → Outcome State (List Key)
  | .stored =>
    match h.extra.keys with
    | none => invalid h
    | some xs => (.normal xs,h)
  | .listed terms =>
    let (keys,next) := materialize h terms
    (.normal keys,next)

def KeysTrap.run (h : Realm) : KeysTrap → Outcome State (List Key)
  | .raise => thrown h
  | .result false keys => returned h keys
  | .result true keys => match increment h with
    | none => invalid h
    | some next => returned next keys

def OwnTrap.run (h : Realm) (key : Key) : OwnTrap → Outcome State Proxies.Report
  | .raise => thrown h
  | .missing => (.normal .missing,h)
  | .record =>
    match h.extra.log with
    | none => invalid h
    | some prior => (.normal .missing,modify h fun s => {s with log := some (prior ++ [key])})

def hooks (b : Binding) : Proxies.Hooks State :=
  {Proxies.inert with
    link := fun _ id => if id = b.proxy then .live b.target b.handler else .ordinary
    lookup := fun h handler op =>
      if handler = b.handler then
        match op with
        | .keys => (.normal (b.traps.keys.map (fun _ => b.keys)),h)
        | .own => (.normal (b.traps.own.map (fun _ => b.own)),h)
        | _ => (.normal none,h)
      else invalid h
    keys := fun h f handler target =>
      if f = b.keys ∧ handler = b.handler ∧ target = b.target then
        match b.traps.keys with
        | none => invalid h
        | some trap => trap.run h
      else invalid h
    own := fun h f handler target key =>
      if f = b.own ∧ handler = b.handler ∧ target = b.target then
        match b.traps.own with
        | none => invalid h
        | some trap => trap.run h key
      else invalid h}

def methods (b : Binding) : Assign.Ops State :=
  Proxies.methods (hooks b) (fun _ _ _ h => invalid h)

def Call.prepare (h : Realm) (a : Call) : Option (Binding × ObjectId × Realm) := do
  let b ← h.extra.binding
  guard (b.sourceName = a.sourceName)
  if a.freshTarget then
    let (i,ready) := h.allocate {}
    return (b,i,ready)
  else return (b,← h.extra.receiver,h)

def Use.consume (out : Assign.Trace State Objects.Value) (usage : Use) : Option Realm :=
  let h := out.heap
  if h.extra.invalid then none else
  match usage, out.result with
  | .expect true, .typeError => some h
  | .expect false, .throwValue (.object i) =>
    if h.extra.errors.contains i then some h else none
  | .ignore, .normal _ => some h
  | .store, .normal (.object i) =>
    if h.extra.result.isSome then some (modify h fun s => {s with result := some (some i)}) else none
  | _, _ => none

def simple (compare : Bool) (h : Realm) : Statement → Option Realm
  | .target => do
    guard h.extra.receiver.isNone
    let (id,h') := h.allocate {}
    return modify h' fun s => {s with receiver := some id}
  | .result => do
    guard h.extra.result.isNone
    return modify h fun s => {s with result := some none}
  | .count => do
    guard h.extra.count.isNone
    return modify h fun s => {s with count := some 0}
  | .startLog => do
    guard (compare && h.extra.log.isNone)
    return modify h fun s => {s with log := some []}
  | .keyList terms => do
    guard h.extra.keys.isNone
    let (keys,h') := materialize h terms
    return modify h' fun s => {s with keys := some keys}
  | .proxy id entry traps => do
    guard h.extra.binding.isNone
    return install h id entry traps
  | .checkCount n => if h.extra.count = some n then some h else none
  | .absent key => do
    let target ← h.extra.receiver
    let o ← h.node target
    guard (o.own (.string key)).isNone
    return h
  | .identical => do
    let target ← h.extra.receiver
    guard (h.extra.result = some (some target))
    return h
  | .compare =>
    match h.extra.keys with
    | some expected => if compare ∧ h.extra.log = some expected then some h else none
    | none => none
  | .invoke .. => none

def step (compare : Bool) (h : Realm) : Statement → Option Realm
  | .invoke a usage => do
    let (b,target,ready) ← a.prepare h
    let out ← Assign.run (methods b) ready (.object target) [.object b.proxy]
    usage.consume out
  | s => simple compare h s

end JsProof.Test262.ProxyAssignments
