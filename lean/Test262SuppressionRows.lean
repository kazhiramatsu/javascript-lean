import Test262SuppressionProbe
import Test262ResourceConstructRun

/-! Global var bindings, helper invocations and abrupt message conversions run in source order. The next row sees all prior declarations, allocations and property deletions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Suppression
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

open ResourceInspect (Fields)

inductive Fault where
  | typeError | testError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Action where
  | inspect (x : Message) (expected : Fields)
  | abrupt (x : Message) (expected : Fault)
  | missing (explicit expected : Bool)
  deriving Repr, Lean.ToExpr

structure Row where
  name : String
  action : Action
  deriving Repr, Lean.ToExpr

def bindVar := ResourceConstruct.observeAlias .sync

def firstTwo (h : World) : Option Unit := do
  expect h 2 "SuppressedError" (.object 38)
  expect h 2 "undefined" .undef
  expect h 2 "undefined" .undef

def inspect (n : String) (msg : Message) (f : Fields) (h : World) : Option World := do
  firstTwo h
  let p ← prepare h msg
  let (.normal i,u) ← issue p p.heap | none
  let t ← bindVar u n (.object i)
  probe t i (key "message") f

theorem inspected {n msg f h t} (ok : inspect n msg f h = some t) :
    ∃ p i u b, firstTwo h = some () ∧ prepare h msg = some p ∧
      Suppressed.Constructed (ordinary p.heap p.call) (some 38) {message := p.value}
        p.heap (.normal i,u) ∧ bindVar u n (.object i) = some b ∧ Probe b i (key "message") f t := by
  obtain ⟨⟨⟩,initial,a⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,made,b⟩ := Assign.bind_some_iff.mp a
  obtain ⟨⟨out,u⟩,created,c⟩ := Assign.bind_some_iff.mp b
  cases out with
  | normal i =>
    obtain ⟨_,bound,last⟩ := Assign.bind_some_iff.mp c
    exact ⟨_,_,_,_,initial,made,issued created,bound,probed last⟩
  | _ => cases c

def Fault.ctor : Fault → ObjectId
  | .typeError => 20
  | .testError => 34

def Fault.name : Fault → String
  | .typeError => "TypeError"
  | .testError => "Test262Error"

def caught (e : Fault) (r : Outcome Slots ObjectId) : Option World := do
  let (i,t) ← match r with
    | (.typeError,h) => some (ResourcePromise.makeError 12 h)
    | (.throwValue (.object i),h) => some (i,h)
    | _ => none
  expect t i "constructor" (.object e.ctor)
  return t

def abrupt (n : String) (msg : Message) (expected : Fault) (h : World) : Option World := do
  let p ← prepare h msg
  let t ← bindVar p.heap n p.value
  expect t 2 expected.name (.object expected.ctor)
  let (_,u) := makeFunction false t
  firstTwo u
  expect u 2 n p.value
  let r ← issue p u
  caught expected r

theorem catches {n msg e h t} (ok : abrupt n msg e h = some t) :
    ∃ p b u r, prepare h msg = some p ∧ bindVar p.heap n p.value = some b ∧
      Reads .sync b 2 e.name (.object e.ctor) ∧ u = (makeFunction false b).2 ∧
      firstTwo u = some () ∧ Reads .sync u 2 n p.value ∧
      Suppressed.Constructed (ordinary u p.call) (some 38) {message := p.value} u r ∧
      caught e r = some t := by
  obtain ⟨p,ready,a⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,bind,c⟩ := Assign.bind_some_iff.mp a
  obtain ⟨⟨⟩,err,d⟩ := Assign.bind_some_iff.mp c
  obtain ⟨⟨⟩,first,f⟩ := Assign.bind_some_iff.mp d
  obtain ⟨⟨⟩,x,g⟩ := Assign.bind_some_iff.mp f
  obtain ⟨r,made,last⟩ := Assign.bind_some_iff.mp g
  exact ⟨_,_,_,_,ready,bind,expected err,rfl,first,expected x,issued made,last⟩

def omittedArgs (h : World) (explicit : Bool) : Option (Suppressed.Args × World) := do
  expect h 2 "SuppressedError" (.object 38)
  if explicit then
    firstTwo h
    expect h 2 "undefined" .undef
    return ({},h)
  else
    let (i,t) := h.allocate (Arrays.build (some 31) 0 [])
    return ({error := .object i},t)

def hasOwn (h : World) (i : ObjectId) (k : Key) (expected : Bool) : Option Unit := do
  let obj ← h.node i
  guard ((obj.own k).isSome = expected)

def missing (n : String) (explicit expected : Bool) (h : World) : Option World := do
  let (a,u) ← omittedArgs h explicit
  let (i,t) ← create (ordinary u) (some 38) a u
  let b ← bindVar t n (.object i)
  expect b 2 "Object" (.object 15)
  expect b 15 "prototype" (.object 0)
  expect b 0 "hasOwnProperty" (.object 44)
  expect b 44 "call" (.object 23)
  expect b 2 n (.object i)
  hasOwn b i (key "message") expected
  return b

def step (h : World) (r : Row) := match r.action with
  | .inspect m f => inspect r.name m f h
  | .abrupt m e => abrupt r.name m e h
  | .missing x b => missing r.name x b h

def steps (rows : List Row) (h : World) := rows.foldlM step h

inductive Sequence : List Row → World → World → Prop
  | nil : Sequence [] h h
  | cons : step h r = some u → Sequence rs u t → Sequence (r::rs) h t

theorem sequenced {rs h t} : steps rs h = some t ↔ Sequence rs h t := by
  constructor
  · intro ok
    induction rs generalizing h with
    | nil => cases ok; exact .nil
    | cons r rs ih =>
      obtain ⟨u,a,b⟩ := Assign.bind_some_iff.mp ok
      exact .cons a (ih b)
  · intro trace
    induction trace with
    | nil => rfl
    | cons ok _ ih => exact Assign.bind_some_iff.mpr ⟨_,ok,ih⟩

end JsProof.Test262.Suppression
