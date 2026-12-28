import Test262TypedCallbackSyntax

/-!
Strict and non-strict this binding follows OrdinaryCallBindThis. The
callback invocation log is separate from the output writes. An emitted
value must be an element of the destination content type. The physical
proof later checks every conversion, both byte orders, and initialization.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)


structure Frame where
  invocation : Invocation
  bound : V
  deriving Repr

structure Log where
  frames : List Frame := []
  writes : Column := []
  deriving Repr

abbrev Memory := Heap Log
def initial : Memory := {extra:={}}

def noBox : Assign.Boxing Log := fun _ _ => none

def Answer.run (args : List V) : Answer → Option (Objects.Completion V)
  | .give v => some (.normal (.primitive v))
  | .throwTest => some (.throwValue (.object errorId))
  | .accumulator sub big => do
    let .primitive value::_ := args | none
    match value with
    | .big x =>
      guard big
      return .normal (.primitive (.big (if sub then x-1 else x+1)))
    | .number _ =>
      guard (!big)
      let n ← ByteConversions.integer value
      guard (n.natAbs < 2^53)
      return .normal (.primitive (.number (.ofInt (if sub then n-1 else n+1))))
    | _ => none

def invoke (strict : Bool) (c : Call) (h : Memory) (call : Invocation) :
    Option (Outcome Log V) := do
  guard (decide (call.callback = .object callbackId))
  let (self,t) ← ArrayCallback.bindThis noBox globalId strict h call.thisArg
  let answer ← c.answer.run call.args
  return (answer,{t with extra:={t.extra with frames:=⟨call,self⟩::t.extra.frames}})

def compatible (f : Family) : Datum → Bool
  | .number _ => decide (f = .numeric)
  | .big _ => decide (f = .big)
  | _ => false

def emit (f : Family) (h : Memory) (i : Nat) (v : V) : Option (Outcome Log Unit) := do
  let .primitive d := v | none
  guard (decide (i = h.extra.writes.length) && compatible f d)
  return (.normal (),{h with extra:={h.extra with writes:=d::h.extra.writes}})

abbrev Machine := TypedArrays.Callback.Plan Log
def machine (p : Program) (strict : Bool) (c : Call) : Machine where
  hooks := ⟨fun _ i => original p.cells i,invoke strict c,emit p.family⟩
  method := c.method
  receiver := targetId
  callback := callbackId
  extra := c.extra.map (Val.run strict)
  length := p.cells.length
  sink := sinkId

def execute (p : Program) (strict : Bool) (c : Call) :=
  (machine p strict c).run initial

def goodExit (q : Exit) : Objects.Completion V → Bool
  | .normal _ => decide (q = .normal)
  | .typeError => decide (q = .typeError)
  | .throwValue v => decide (q = .testError ∧ v = .object errorId)

def column (f : Family) (values : Column) : Sample := ⟨f,false,false,false,values⟩

inductive Target where
  | none
  | before (xs : Column)
  | after (xs : Column)
  deriving Repr

def destination (p : Program) (c : Call) (out : Trail Log) : Option Target := do
  let xs := out.heap.extra.writes.reverse
  match c.method,out.result with
  | .map,.normal (.object id) =>
    guard (decide (id = sinkId ∧ xs.length = p.cells.length))
    return .before xs
  | .filter,.normal (.object id) =>
    guard (decide (id = sinkId ∧ xs.length ≤ p.cells.length))
    return .after xs
  | .map,.normal _ | .filter,.normal _ => none
  | .map,_ =>
    guard xs.isEmpty
    return .before (List.replicate p.cells.length (FamilyZero p.family))
  | _,_ =>
    guard xs.isEmpty
    return .none

def Target.checked (f : Family) : Target → Bool
  | .none => true
  | .before xs | .after xs => (column f xs).check

def nth {α : Type} : List α → Nat → Option α
  | [],_ => none
  | x::_,0 => some x
  | _::xs,n+1 => nth xs n

def Query.run (p : Program) (c : Call) (out : Trail Log) : Query → Option V
  | .count => if c.effect = .count then some (num out.heap.extra.frames.length) else none
  | .marked => if c.effect = .mark then some (flag (!out.heap.extra.frames.isEmpty)) else none
  | .result => match out.result with | .normal x => some x | _ => none
  | .item i => original p.cells i
  | .logLength =>
    if c.effect = .saveThis ∨ c.effect = .saveArgs then
      some (num out.heap.extra.frames.length) else none
  | .thisLength => c.thisWidth.map num
  | .receiver i => do
    guard (c.effect = .saveThis)
    return (← nth out.heap.extra.frames.reverse i).bound
  | .argLength i => do
    guard (c.effect = .saveArgs)
    return num (← nth out.heap.extra.frames.reverse i).invocation.args.length
  | .arg i j => do
    guard (c.effect = .saveArgs)
    let frame ← nth out.heap.extra.frames.reverse i
    nth frame.invocation.args j

def Call.check (p : Program) (strict : Bool) (c : Call) := Id.run do
  let some out := execute p strict c | return false
  let some target := destination p c out | return false
  return goodExit c.exit out.result && target.checked p.family &&
    c.assertions.all fun test =>
      decide (test.actual.run p c out = some (test.expected.run strict))

def verifyMode (p : Program) (strict : Bool) := p.calls.all (Call.check p strict)
def verify (p : Program) :=
  !p.calls.isEmpty && p.sample.check && verifyMode p false && verifyMode p true
end JsProof.Test262.TypedCallback
