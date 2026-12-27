import Test262GeneratorMethodSyntax
import ObjectArgumentsMap
import Test262CallbackValue

/-!
Generator-local code. A yield leaves its continuation on a stack and
does not provide the next argument until resumption. Dropped values
are still evaluated in order. The supported iterator delegation target
is a fresh synchronous generator declared in this Script.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

abbrev V := Objects.Value

def Home.inside (strict : Bool) : Home → Bool
  | .prototype _ => true
  | _ => strict

def Action.valid (strict : Bool) (c : Code) : Action → Bool
  | .inert .namedFunction => !strict
  | .inert (.inner x) => !strict && c.body.length == 1 && !c.params.contains x
  | .count x _ => c.body.length == 1 && !c.params.contains x
  | _ => true

def Definition.valid (strict : Bool) (d : Definition) : Bool :=
  let s := d.path.home.inside strict
  (!(d.path.home == .binding && d.path.name == "yield" && strict)) &&
    d.code.body.all (Action.valid s d.code)

def Command.valid (strict : Bool) : Command → Bool
  | .define _ defs => defs.all (Definition.valid strict)
  | _ => true

def Program.modeOK (strict : Bool) (p : Program) : Bool :=
  p.commands.all (Command.valid strict)

inductive Op where
  | load (e : Scalar)
  | drop
  | pause
  | finish
  | add
  | choose (yes no : Pause)
  | delegate (name : String)
  | write (i : Nat) (v : Datum)
  | store (name : String)
  | reenter (name : String) (sent : Datum)
  | caught (v : Datum)
  deriving Repr

def Pause.compile : Pause → List Op
  | .single e => [.load e,.pause]
  | .nested e => [.load e,.pause,.pause]
  | .delegate x => [.delegate x]

def Expr.compile : Expr → List Op
  | .scalar e => [.load e]
  | .pause p | .group p => p.compile
  | .comma a b => a.compile ++ [.drop] ++ b.compile
  | .add a b => a.compile ++ b.compile ++ [.add]
  | .branch p y n => p.compile ++ [.choose y n]

-- In this isolated bounded loop only the yielded counter is observable.
-- Resumption discards the received value before advancing the counter.
def counting (i : Nat) : Nat → List Op
  | 0 => []
  | steps+1 =>
    .load (.leaf (.value (.number (.ofNat i)))) :: .pause :: .drop :: counting (i+1) steps

def Action.compile : Action → List Op
  | .eval e => e.compile ++ [.drop]
  | .returned e => e.compile ++ [.finish]
  | .store x p => p.compile ++ [.store x]
  | .write i v => [.write i v]
  | .reenter x sent => [.reenter x sent]
  | .inert _ => []
  | .array p | .block p | .tryYield _ p => p.compile ++ [.drop]
  | .catchYield _ v => [.caught v,.pause,.drop]
  | .count _ n => counting 0 n

structure Frame where
  code : List Op
  stack : List V := []
  strict : Bool
  params : List String
  actual : List V
  slots : Object
  deriving Repr

def Definition.enter (strict : Bool) (d : Definition) (args : List V) : Frame :=
  {code := d.code.body.flatMap Action.compile,strict := d.path.home.inside strict,
   params := d.code.params,actual := args,slots := Arguments.visible 0 args}

def Frame.slot (f : Frame) (i : Nat) : Option V :=
  match f.slots.own (Assign.indexKey i) with
  | none => some .undef
  | some (.data v ..) => some v
  | _ => none

def Frame.write (f : Frame) (i : Nat) (v : V) : Option Frame := do
  let k := Assign.indexKey i
  let some (.data _ true true true) := f.slots.own k | none
  return {f with slots := f.slots.put k (.fresh v)}

def position (x : String) : List String → Option Nat
  | [] => none
  | y::ys => if x = y then some 0 else (position x ys).map Nat.succ

def Frame.link (f : Frame) (i : Nat) : Arguments.Binding :=
  match Arguments.atIndex f.actual i with
  | none => ⟨.undef,false⟩
  | some v => ⟨v,!f.strict⟩

def Frame.formal (f : Frame) (i : Nat) : V :=
  ((f.link i).sync (f.slots.own (Assign.indexKey i))).value

def plus : V → V → Option V
  | .primitive .undef,.primitive .undef
  | .primitive .undef,.primitive (.number _)
  | .primitive (.number _),.primitive .undef => some (.primitive (.number .nan))
  | .primitive (.number a),.primitive (.number b) =>
    do return .primitive (.number (← CallbackScripts.exactAdd a b))
  | _,_ => none
end JsProof.Test262.GeneratorMethod
