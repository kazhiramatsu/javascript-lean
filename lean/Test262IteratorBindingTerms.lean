import Test262IteratorBindingRun

/-! All arrows in one factory array share a calling convention.
Keep the method itself, the bound receiver form and the bound
argument separate. The object shorthand requires a next binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorBinding
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume)
open IteratorPlan (Apply Method)
open IteratorInputs (Atom)

def directItem (x y : String) (ts : Input) : Option (Apply × Input) := do
  guard (distinct [x,y])
  let .word k :: tail ← consume [.word x,.dot] ts | none
  guard (k == "map" || k == "filter" || k == "flatMap")
  return (⟨← Method.ofName k,.noArgs⟩,← consume [.lp,.word y,.rp] tail)

def boundItem (x : String) (ts : Input) : Option ((Mode × Apply) × Input) := do
  guard (BoundInvocation.identifier x)
  let .word name :: tail ← consume [.word "Iterator",.dot,.word "prototype",.dot] ts | none
  let m ← Method.ofName name
  guard m.suspends
  let tail ← consume [.dot,.word "bind",.lp] tail
  let (style,t) ← match tail with
    | .lc :: .word "next" :: .rc :: .comma :: t => do
      guard (x == "next")
      some (Mode.bindNext,t)
    | .word y :: .comma :: t => do
      guard (x == y)
      some (Mode.bindReceiver,t)
    | _ => none
  let (arg,.rp :: rest) ← IteratorLazy.actionArg t | none
  match m,arg with
  | .take,.limit _ | .drop,.limit _
  | .map,.callable _ _ | .filter,.callable _ _ | .flatMap,.callable _ _ =>
    return ((style,⟨m,arg⟩),rest)
  | _,_ => none

def factoryItem (ts : Input) : Option ((Mode × Apply) × Input) := do
  let (xs,t) ← IteratorClosure.parameters ts
  match xs with
  | [x] => boundItem x t
  | [x,y] =>
    let (a,u) ← directItem x y t
    return ((.direct,a),u)
  | _ => none

def consistent : Mode → Mode → Bool
  | .direct,.direct | .bindNext,.bindNext | .bindReceiver,.bindReceiver => true
  | _,_ => false

theorem consistent_eq {a b} (ok : consistent a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases ok

def rest (mode : Mode) : Nat → Reader (List Apply)
  | _,.rb :: .semi :: t | _,.comma :: .rb :: .semi :: t => some ([],t)
  | n+1,.comma :: t => do
    let ((m,a),u) ← factoryItem t
    guard (consistent mode m)
    let (as,t) ← rest mode n u
    return (a::as,t)
  | _,_ => none

def value (ts : Input) : Option (Atom × Input) := do
  let (arg,t) ← IteratorInputs.atom {} ts
  match arg with
  | .symbol _ | .scalar _ | .plain | .array => return (arg,t)
  | _ => none

def errorName (ts : Input) : Option (Bool × Input) := do
  let .word name :: .comma :: t ← consume [.word "assert",.dot,.word "throws",.lp] ts | none
  guard (name == "TypeError" || name == "RangeError")
  return (name == "TypeError",t)

def directTest (fn : String) (ts : Input) : Option (Test × Input) := do
  let (expected,t) ← errorName ts
  let (atom,t) ← IteratorInputs.atom {} (← consume [.lp,.rp,.arrow,.word fn,.lp] t)
  let (arg,.rp :: t) ← value (← consume [.comma] t) | none
  match atom with
  | .iterator | .prototype =>
    return (.direct atom arg expected,← PrototypeGlobals.finish t)
  | _ => none

def factoryTest (fn : String) (ts : Input) : Option (Test × Input) := do
  if let some (expected,t) := errorName ts then
    let (x,.rp :: t) ← value (← consume [.word fn,.lp] t) | none
    return (.factory x (some expected),← PrototypeGlobals.finish t)
  let (x,.rp :: .semi :: t) ← value (← consume [.word fn,.lp] ts) | none
  return (.factory x none,t)

end JsProof.Test262.IteratorBinding
