import Test262KeyedInsert
import Test262RealmNames
import Test262CompoundNumbers

/-!
Source terms for ECMA-262 2026 Map and WeakMap insertion methods.
Normal source return values, explicit throws and assertion failures
have distinct representations. Callbacks have an explicit single call
site with a finite mutation language.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRequest
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base Reply)
open ObjectBox (World)

abbrev Tokens := KeyedInsert.Tokens
def lexAll := KeyedInsert.lexAll

structure Write where
  owner : String
  k : Leaf
  v : Leaf
  deriving Repr, Lean.ToExpr

inductive End where
  | emit (d : Datum)
  | raises
  deriving Repr, Lean.ToExpr

inductive Body where
  | plain (change : Option Write) (exit : End)
  | probe (expectedThis arity : Datum) (value : Leaf)
  | countThrow (name : String) (delta : Number)
  | capture (target : String)
  deriving Repr, Lean.ToExpr

def Body.strict : Body → Bool
  | .probe .. => true
  | _ => false

inductive Argument where
  | value (item : Leaf)
  | inlineFn (body : Body)
  deriving Repr, Lean.ToExpr

structure Request where
  name : String
  op : Keyed.Insert.Op
  keyExpr : Leaf
  argument : Argument
  deriving Repr, Lean.ToExpr

inductive Expr where
  | base (b : Base)
  | method (name : String) (call : KeyedTable.Call)
  | insert (q : Request)
  deriving Repr, Lean.ToExpr

def Expr.inserts : Expr → Bool
  | .insert _ => true
  | _ => false

def Expr.strict : Expr → Bool
  | .insert ⟨_,_,_,.inlineFn b⟩ => b.strict
  | _ => false

inductive Fault where
  | error
  | typeError
  deriving Repr, Lean.ToExpr

inductive Cmd where
  | bind (b : KeyedTable.Binding) (name : String) (e : Expr)
  | define (x : String) (body : Body)
  | effect (e : Expr)
  | same (left right : Expr)
  | throws (kind : Fault) (e : Expr)
  deriving Repr, Lean.ToExpr

def Cmd.inserts : Cmd → Bool
  | .same x y => x.inserts || y.inserts
  | .bind _ _ e | .throws _ e | .effect e => e.inserts
  | .define .. => false

def Cmd.observes : Cmd → Bool
  | .same .. | .throws .. => true
  | .effect e => e.strict
  | _ => false

def Cmd.strict : Cmd → Bool
  | .same x y => x.strict || y.strict
  | .bind _ _ e | .throws _ e | .effect e => e.strict
  | .define _ b => b.strict

structure Program where
  body : List Cmd
  deriving Repr, Lean.ToExpr

def Program.strict (p : Program) := p.body.any Cmd.strict

namespace Read
open KeyedTable.Read (Reader take word text datum items)

def name : Reader String := fun t => do
  let (x,t) ← word t
  guard (Realm.available x)
  return (x,t)

def leaf : Reader Leaf := fun t => do
  if let some (d,t) := datum t then return (.literal d,t)
  if let some (e,t) := KeyedTable.Read.symbol t then return (e,t)
  if let some (e,t) := KeyedTable.Read.object t then return (e,t)
  if let some t := take [.word "Symbol",.lp] t then
    let (.number n,t) ← datum t | none
    return (.symbol (some (← ObjectBox.text (.primitive (.number n)))),← take [.rp] t)
  let (x,t) ← name t
  return (.localVar x,t)

def pair : Reader KeyedTable.Item := fun t => do
  let (k,t) ← leaf (← take [.lb] t)
  let (v,t) ← leaf (← take [.comma] t)
  return (.array [k,v],← take [.rb] t)

def base : Reader Base := fun t => do
  if let some t := take [.word "new"] t then
    let (b,t) ← KeyedTable.Read.kind t
    guard b.paired
    let t ← take [.lp] t
    if let some t := take [.rp] t then return (.construct (.direct b) .omit,t)
    let (xs,t) ← items pair .rb 32 (← take [.lb] t)
    return (.construct (.direct b) (.array xs),← take [.rp] t)
  let (e,t) ← leaf t
  return (.leaf e,t)

def close (t : Tokens) := take [.rc] ((take [.semi] t).getD t)

def throwing (t : Tokens) : Option Tokens := do
  let t ← take [.word "throw",.word "new",.word "Error",.lp] t
  let t := ((text t).map Prod.snd).getD t
  close (← take [.rp] t)

def assertion (t : Tokens) :=
  take [.word "assert",.dot,.word "sameValue",.lp] t

def expected : Reader Datum := fun t => do
  let (d,t) ← datum (← take [.comma] t)
  return (d,← take [.rp,.semi] t)

end Read
end JsProof.Test262.KeyedRequest
