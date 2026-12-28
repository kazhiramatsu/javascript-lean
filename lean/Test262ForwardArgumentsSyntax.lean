import ObjectFunctionArguments
import Test262ForwardReceiver
import Test262BoundInvocationFunction
import Test262NumberText

/-! Argument transport for dynamically compiled functions. Source
fragments, call sites and observations are independent data. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardArguments
open Values (Text Datum)

structure Generator where
  counter : String
  owner : String
  stem : Text
  deriving Repr, Lean.ToExpr

inductive Fragment where
  | literal (s : Text)
  | generated (x : String)
  deriving Repr, Lean.ToExpr

structure Source where
  parts : List Fragment
  body : Text
  deriving Repr, Lean.ToExpr

structure Formal where
  name : String
  length : Bool
  deriving Repr, Lean.ToExpr

structure Target where
  params : List String
  property : String
  rhs : List Formal
  deriving Repr, Lean.ToExpr

inductive Receiver where
  | nullish (v : Datum)
  | current
  | binding (name : String)
  deriving Repr, Lean.ToExpr

inductive Supply where
  | primitive (v : Datum)
  | array (constructorForm : Bool) (elements : List Datum)
  | outerArgs
  | carried (values : List Datum)
  deriving Repr, Lean.ToExpr

structure Site where
  source : Source
  receiver : Receiver
  apply : Bool
  operands : List Supply
  deriving Repr, Lean.ToExpr

inductive Outer where
  | direct
  | iife (args : List Datum)
  | construct (name output : String) (args : List Datum) (returnedLocal : Option String)
  deriving Repr, Lean.ToExpr

inductive Follow where
  | direct
  | index (i : Nat)
  | length
  | constructorRef
  deriving Repr, Lean.ToExpr

inductive Expected where
  | scalar (d : Datum)
  | arrayCtor
  deriving Repr, Lean.ToExpr

structure Query where
  guardIf : Bool
  typeof : Bool
  base : ForwardReceiver.Base
  property : String
  follow : Follow
  expected : Expected
  deriving Repr, Lean.ToExpr

structure Program where
  producer : Option Generator
  top : Option String
  outer : Outer
  site : Site
  checks : List Query
  deriving Repr, Lean.ToExpr

def globals (p : Program) :=
  let gen := match p.producer with | some g => [g.counter,g.owner] | none => []
  let ctor := match p.outer with | .construct x y _ _ => [x,y] | _ => []
  gen ++ p.top.toList ++ ctor

def visible (p : Program) :=
  match p.outer with
  | .construct _ _ _ (some x) => some x
  | _ => p.top

def validNames (p : Program) (fn : Target) :=
  let xs := globals p
  BoundInvocation.distinct xs && !xs.contains fn.property &&
    !p.checks.any (fun q => xs.contains q.property) &&
    (match p.outer with
    | .construct ctor _ _ (some x) =>
      BoundInvocation.identifier x && x != ctor && p.top.isNone &&
        !p.producer.any (fun g => x == g.owner || x == g.counter)
    | _ => true) &&
    (match p.site.receiver with
    | .binding x => visible p == some x
    | _ => true)

end JsProof.Test262.ForwardArguments
