import Test262CallArgumentsNames

/-!
Script operations record the sequence of guard operands along the passing path. The reader separately consumes the full diagnostic expressions. Calls with object results expose only type checks, member access, and comparisons against primitive strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallArguments
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open Objects.Assign (indexKey lengthKey)
open Objects.Arguments (Binding visible size)
open ArgumentScripts (withMethods calleeDescriptor calleeKey)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Text)
open FunctionReturn (Frame Env enter)

open FunctionResolution (string)
open BindingScope (removeBinding install ordinary formal overwrite prior)

abbrev Mode := FunctionReturn.Mode

inductive Program
  | localBinding (typeofResult : Bool) (a b : Text) (x y : Nat)
  | loop (all : Bool) (a b : Text) (x y : Nat)
  | dropped (arg : Nat) (replacement : Option Nat) (restored : Option (Text × Text))
      (expected : Nat)
  | formalValue (x y : Nat)
  | localWrite (answer : Text) (a b c : Nat)
  | twoCalls (answer x kind y : Text)
  | early (answer : Text) (a b c : Nat) (expected : Text)
  | outer (answer x : Text)
  | length (three : Bool) (a b c : Text) (x y n m : Nat) (zero : Option Nat)
  | snapshot (func : Bool) (kind : Text) (length : Nat)
  | whitespace
  | declaration (d : Names.Definition)
  | parameterEval (expected : Nat)
  deriving Lean.ToExpr

def Program.mode : Program → Mode
  | .loop .. | .dropped .. | .length .. | .whitespace => .both
  | _ => .sloppy

def deleteBinding (strict ask : Bool) (args : List V) : Option (List V) := do
  let (ok,s) ← removeBinding (install strict {} args [])
  if ask then
    let .object _ ← s.frame.get "arguments" | none
    pure [str "object"]
  else pure [flag ok]

def loop (strict all : Bool) (args : List V) : Option (List V) := do
  let s ← Loop.run strict all args
  pure [flag s.flag]

def update (s : State) : Option Nat → Option State
  | none => some s
  | some w => assign s (num w)

def after (s : State) : Option (Text × Text) → Option (List V)
  | none => pure [s.param.value]
  | some (x,_) => do
    let t ← recreate s (string x)
    pure [← readAt t.heap 0,t.param.value]

def dropIndex (strict : Bool) (v : Nat) (replacement : Option Nat)
    (restored : Option (Text × Text)) : Option (List V) := do
  let s ← update (start strict (num v)) replacement
  let (true,t) ← erase s | none
  let x ← readAt t.heap 0
  pure (x :: (← after t restored))

def readLength (strict three : Bool) (xs : List V) : Option V := do
  let args := if three then ["param1","param2","param3"] else []
  let active := (enter strict args xs).assign "arguments" (.object 1)
  let .object 1 ← active.get "arguments" | none
  count (make strict active.actual)

theorem arguments_length (strict three : Bool) (xs : List V) :
    readLength strict three xs = some (num xs.length) :=
  count_actual strict xs

def lengths (strict three : Bool) (a b c : Text) (x y : Nat) (zero : Option Nat) : Option (List V) := do
  let u ← readLength strict three [string a]
  let v ← readLength strict three [string b,string c,num x,num y,.object 2]
  if zero.isSome then pure [u,v,← readLength strict three []]
  else pure [u,v]

def noText : V → Option V
  | .object _ => some (flag false)
  | _ => none

def execute (strict : Bool) : Program → Option (List V)
  | .localBinding ask a b x y => deleteBinding strict ask (Loop.input a b x y)
  | .loop all a b x y => loop strict all (Loop.input a b x y)
  | .dropped v replacement restored _ => dropIndex strict v replacement restored
  | .formalValue x _ => do pure [← (formal [num x] []).get "arguments"]
  | .localWrite x a b c => do pure [← overwrite (string x) [num a,num b,num c] false]
  | .early x a b c _ => do pure [← overwrite (string x) [num a,num b,num c] true]
  | .twoCalls x y .. => do
    let env := prior (string x)
    let .primitive .undef ← (formal [] env).get "arguments" | none
    pure [str "undefined",← (formal [string y] env).get "arguments"]
  | .outer x y => do
    let env := prior (string x)
    let a ← noText (← (ordinary [] env).get "arguments")
    let b ← noText (← (ordinary [string y] env).get "arguments")
    pure [a,b]
  | .length three a b c x y _ _ zero => lengths strict three a b c x y zero
  | .snapshot func .. => do
    let s ← BindingScope.initializeDefault strict func
    let .object 1 ← BindingScope.saved s | none
    pure [str "object",← count s.args]
  | .whitespace => Names.emptyCalls strict
  | .declaration d => Names.observe strict d
  | .parameterEval _ => Names.paramCall strict (.object 7)

end JsProof.Test262.CallArguments
