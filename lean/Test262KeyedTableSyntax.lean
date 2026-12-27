import ObjectKeyedConsume
import Test262ClassBoxed
import Test262DataViewNumericScan
import Test262SymbolPool
import ObjectArrayCreate
import ObjectLineage

/-!
Expressions retain the base, each method call, its actual this argument,
and argument order. A fresh array literal as an iterable is separate from
an array appearing as an item. Only an empty derived class is allowed.
The lexical allowlists keep local names, derived constructors, the
assertion intrinsics and all built-ins disjoint.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedTable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Keyed (Method)

abbrev Brand := Keyed.Kind

structure Derived where
  name : String
  kind : Brand
  deriving Repr, Lean.ToExpr

inductive Leaf where
  | literal (d : Datum)
  | localVar (name : String)
  | blank
  | field (name : Text) (d : Datum)
  | emptyArray
  | symbol (desc : Option Text)
  | intern (desc : Text)
  | wellKnown (c : Symbols.Constant)
  | proto (b : Brand)
  | protoOf (x : String)
  deriving Repr, Lean.ToExpr

inductive Item where
  | atom (v : Leaf)
  | array (items : List Leaf)
  deriving Repr, Lean.ToExpr

inductive Initial where
  | omit
  | nullish (d : Datum)
  | array (items : List Item)
  deriving Repr, Lean.ToExpr

inductive Ctor where
  | direct (b : Brand)
  | derived (x : String)
  deriving Repr, Lean.ToExpr

inductive Base where
  | leaf (v : Leaf)
  | construct (ctor : Ctor) (items : Initial)
  deriving Repr, Lean.ToExpr

structure Call where
  method : Method
  explicitThis : Option String
  args : List Leaf
  deriving Repr, Lean.ToExpr

structure Expr where
  base : Base
  calls : List Call
  deriving Repr, Lean.ToExpr

inductive Binding where
  | constant
  | mutableVar
  | update
  deriving Repr, Lean.ToExpr

inductive Command where
  | bind (binding : Binding) (name : String) (e : Expr)
  | run (e : Expr)
  | same (equal : Bool) (left right : Expr)
  | truth (expected : Bool) (value : Expr)
  | belongs (name : String) (b : Brand)
  | raises (e : Expr)
  deriving Repr, Lean.ToExpr

def Command.observes : Command → Bool
  | .bind .. | .run .. => false
  | _ => true

structure Program where
  cls : Option Derived
  commands : List Command
  deriving Repr, Lean.ToExpr

abbrev Tokens := Lex.Tokens

def lexAll (s : String) : Result Tokens :=
  match DataViewNumericScan.first s with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported keyed method token"

namespace Read

inductive Atom where
  | lp | rp | lb | rb | lc | rc | dot | semi | comma | colon | eq | next | arrow
  | bang | plus | minus | word (name : String) | str (s : Text)
  | decimal (n : Nat) | fraction (c : Nat) (e : Int) | bigint (n : Int)
  deriving DecidableEq

def narrow : Lex.Kind → Option Atom
  | .bang => some .bang
  | .lp => some .lp
  | .rp => some .rp
  | .lb => some .lb
  | .rb => some .rb
  | .lc => some .lc
  | .rc => some .rc
  | .dot => some .dot
  | .semi => some .semi
  | .comma => some .comma
  | .colon => some .colon
  | .gt => some .eq
  | .question => some .next
  | .word "=>" => some .arrow
  | .sign false => some .plus
  | .sign true => some .minus
  | .word x => some (.word x)
  | .text s => some (.str s)
  | .decimal n => some (.decimal n)
  | .fraction c e => some (.fraction c e)
  | .bigint n => some (.bigint n)
  | _ => none

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def take : List Atom → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if narrow t.kind = some k then take ks ts else none

def word : Reader String
  | ⟨.word x,_,_⟩::ts => some (x,ts)
  | _ => none

def text : Reader Text
  | ⟨.text s,_,_⟩::ts => some (s,ts)
  | _ => none

def unsigned : Reader Number
  | ⟨.decimal n,_,_⟩::ts => if n < 10^20 then some (.ofNat n,ts) else none
  | ⟨.fraction c e,_,_⟩::ts => do return (← Decimal.ofParts false c e,ts)
  | ⟨.word "NaN",_,_⟩::ts => some (.nan,ts)
  | ⟨.word "Infinity",_,_⟩::ts => some (.posInfinity,ts)
  | t => do
    let (name,t) ← word (← take [.word "Number",.dot] t)
    match name with
    | "NaN" => return (.nan,t)
    | "POSITIVE_INFINITY" => return (.posInfinity,t)
    | "NEGATIVE_INFINITY" => return (.negInfinity,t)
    | _ => none

def number : Reader Number
  | ⟨.sign b,_,_⟩::ts => do
    let (n,t) ← unsigned ts
    return (if b then n.negate else n,t)
  | ts => unsigned ts

def datum : Reader Datum
  | ⟨.text s,_,_⟩::ts => some (.text s,ts)
  | ⟨.sign true,_,_⟩::⟨.bigint n,_,_⟩::ts => some (.big (-n),ts)
  | ⟨.bigint n,_,_⟩::ts => some (.big n,ts)
  | ⟨.word "false",_,_⟩::ts => some (.flag false,ts)
  | ⟨.word "true",_,_⟩::ts => some (.flag true,ts)
  | ⟨.word "undefined",_,_⟩::ts => some (.undef,ts)
  | ⟨.word "null",_,_⟩::ts => some (.null,ts)
  | ts => do
    let (n,t) ← number ts
    return (.number n,t)


def kind : Reader Brand
  | ⟨.word "Map",_,_⟩::t => some (.map,t)
  | ⟨.word "Set",_,_⟩::t => some (.set,t)
  | ⟨.word "WeakMap",_,_⟩::t => some (.weakMap,t)
  | ⟨.word "WeakSet",_,_⟩::t => some (.weakSet,t)
  | _ => none

def className (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word t
  guard (["M","S","WM","WS"].contains x)
  return (x,t)

def name (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word t
  guard (["a","b","c","d","e","f","i","k","x","y","z","o","v",
    "s","m","s1","s2","m1","m2","m3","set","map","set1","set2","map1","map2",
    "ws","wm","weakMap","weakmap","weakSet","weakset","result","number","bigint",
    "foo","bar","baz","qux","first","second","third","item","obj","object","arr",
    "key","key1","key2","key3","value","value1","value2","value3","other",
    "symbol","sym","symb","sym1","sym2","symbol1","symbol2","obj1","obj2",
    "registered","registeredSymbol","unregisteredSymbol","wellKnown","wellKnownSymbol",
    "regularSymbol","str","num","nan","undef","bool"].contains x)
  return (x,t)

end Read
end JsProof.Test262.KeyedTable
