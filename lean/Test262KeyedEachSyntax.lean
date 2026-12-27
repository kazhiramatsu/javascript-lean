import ObjectKeyedForEach
import Test262KeyedTable
import ObjectArrayEnds
import ObjectArrayAssign
import ObjectCallbackFrames
import ObjectDelete

/-!
Syntax retains the formal list, normal or arrow mode, explicit this
argument, condition, body order, callback return, expected fault kind,
and every external observer. Disjoint reserved names separate callback
locals, outer log buffers and ordinary collection bindings.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry)

abbrev Tokens := KeyedTable.Tokens
abbrev lexAll := KeyedTable.lexAll

inductive Fault where
  | error | test | typeError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Params where
  | empty | one | pair | triple | set | arrow
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Log where
  | value | pair | triple | receiver
  deriving Repr, Lean.ToExpr

inductive When where
  | count | value
  deriving Repr, Lean.ToExpr

inductive Target where
  | external | param
  deriving Repr, Lean.ToExpr

structure Edit where
  target : Target
  call : KeyedTable.Call
  deriving Repr, Lean.ToExpr

inductive ValueRef where
  | value | entry | receiver | owner
  deriving Repr, Lean.ToExpr

inductive Expect where
  | localVar | shift | undef | outer (name : String)
  deriving Repr, Lean.ToExpr

inductive Inner where
  | record (mode : Log)
  | localShift
  | compare (same : Bool) (actual : ValueRef) (expected : Expect)
  | update (test : When) (cmp : Datum) (edits : List Edit)
  | increment (name : String)
  | raises (err : Fault)
  | returnTrue
  deriving Repr, Lean.ToExpr

structure Closure where
  params : Params
  body : List Inner
  deriving Repr, Lean.ToExpr

inductive Callback where
  | named
  | inlineFn (fn : Closure)
  | noncallable (leaf : Leaf)
  deriving Repr, Lean.ToExpr

structure Call where
  owner : String
  callback : Callback
  receiver : Option String
  deriving Repr, Lean.ToExpr

inductive Check where
  | normal
  | result (b : Binding)
  | undef
  | raises (err : Fault)
  deriving Repr, Lean.ToExpr

inductive Actual where
  | counter (name : String)
  | length (name : String)
  | indexed (name : String) (i : Nat) (field : Option String)
  | property (name : String) (field : String)
  deriving Repr, Lean.ToExpr

inductive Expected where
  | leaf (v : Leaf)
  | outer (name : String)
  | scriptThis
  deriving Repr, Lean.ToExpr

inductive Command where
  | regular (cmd : KeyedTable.Command)
  | array (b : Binding) (name : String) (vs : List Datum)
  | fromArray (name : String)
  | saveThis
  | receiver (name : String)
  | callback (fn : Closure)
  | counter (name : String)
  | invoke (call : Call) (check : Check)
  | pop (b : Binding)
  | observe (a : Actual) (e : Expected)
  deriving Repr, Lean.ToExpr

def Inner.observes : Inner → Bool
  | .compare .. => true
  | _ => false

def Command.observes : Command → Bool
  | .regular cmd => cmd.observes
  | .invoke _ .undef | .invoke _ (.raises _) | .observe .. => true
  | _ => false

def Command.calls : Command → Bool
  | .invoke .. => true
  | _ => false

structure Program where
  body : List Command
  deriving Repr, Lean.ToExpr
end JsProof.Test262.KeyedEach
