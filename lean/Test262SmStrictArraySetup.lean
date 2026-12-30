import Test262SmStrictArrayShell
import ObjectArrayDescriptor
import ObjectArrayCreate

/-!
Hoist the closed factory declarations before checking any direct eval request. Object entries are ascending own integer names followed by an ordinary length property. Arrays use literal elisions and exotic length. Each partial descriptor updates a present own property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictArray
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

inductive Lock where
  | readOnly | fixed
  deriving Repr, Lean.ToExpr, DecidableEq

def Lock.fields : Lock → Objects.Properties.Fields
  | .readOnly => {writable:=some false}
  | .fixed => {configurable:=some false}

abbrev Cells := List (Option Nat)

structure Seed where
  array : Bool
  cells : Cells
  atIndex : Nat
  lock : Lock
  deriving Repr, Lean.ToExpr

def Seed.slots (s : Seed) : Arrays.Slots := s.cells.map (Option.map num)
def root := 0
def arrayProto := 4
def source := 6

def Seed.literal (s : Seed) : Object :=
  if s.array then Arrays.build (some arrayProto) s.cells.length s.slots
  else {prototype:=some root,properties:=Arrays.cells 0 s.slots ++
    [(lengthKey,.fresh (num s.cells.length))]}

def Seed.prepare (s : Seed) : Option Object :=
  let k := indexKey s.atIndex
  if s.array then Arrays.element s.literal s.cells.length true k s.lock.fields
  else Objects.Properties.define s.literal k s.lock.fields

def Seed.Prepared (s : Seed) (o : Object) :=
  let k := indexKey s.atIndex
  if s.array then Arrays.Element s.literal s.cells.length true k s.lock.fields o
  else Objects.Properties.Applied s.literal k s.lock.fields o

theorem prepared_iff {s : Seed} {o} : s.prepare = some o ↔ s.Prepared o := by
  unfold Seed.prepare Seed.Prepared
  cases s.array
  · exact Objects.Properties.define_iff
  · exact Arrays.element_iff

def finishLock (cells : Cells) (arr : Bool) (t : Tokens) : Option (Seed × Tokens) := do
  let (i,t) ← numberToken (← take [.comma] t)
  guard ((cells.drop i).head?.join.isSome)
  let t ← take [.comma,.lc] t
  let (lock,t) ← match t with
    | ⟨.word "writable",_⟩::tail => some (Lock.readOnly,tail)
    | ⟨.word "configurable",_⟩::tail => some (Lock.fixed,tail)
    | _ => none
  let t ← finish (← take [.colon,.word "false",.rc,.rp] t)
  pure (⟨arr,cells,i,lock⟩,t)

-- Increment the index for a comma in an element position. A separator
-- after a number is not itself an elision.
def arrayCells : Nat → Tokens → Option (Cells × Tokens)
  | 0,_ => none
  | _+1,⟨.rb,_⟩::t => some ([],t)
  | n+1,⟨.comma,_⟩::t => do
    let (xs,t) ← arrayCells n t
    pure (none::xs,t)
  | n+1,⟨.number x,_⟩::⟨.comma,_⟩::t => do
    let (xs,t) ← arrayCells n t
    pure (some x::xs,t)
  | _+1,⟨.number x,_⟩::⟨.rb,_⟩::t => some ([some x],t)
  | _,_ => none

def objectCells : Nat → Nat → Tokens → Option (Cells × Tokens)
  | 0,_,_ => none
  | _+1,next,⟨.word "length",_⟩::⟨.colon,_⟩::⟨.number size,_⟩::⟨.rc,_⟩::t => do
    guard (size == next)
    pure ([],t)
  | n+1,next,⟨.number i,_⟩::⟨.colon,_⟩::⟨.number x,_⟩::⟨.comma,_⟩::t => do
    guard (decide (next ≤ i ∧ i < 12))
    let (xs,t) ← objectCells n (i+1) t
    pure (List.replicate (i-next) none ++ some x::xs,t)
  | _,_,_ => none

def define := [Lexeme.word "Object",.dot,.word "defineProperty",.lp]

def setup (array : Bool) (ts : Tokens) : Option (Seed × Tokens) := do
  if let ⟨.word "return",_⟩::t := ts then
    guard array
    let (xs,t) ← arrayCells 13 (← take [.lb] (← take define (← tight t)))
    let (s,t) ← finishLock xs true t
    return (s,← take [.rc] t)
  let id := Lexeme.word (if array then "a" else "o")
  let t ← take [.word "var",id,.eq] ts
  let (xs,t) ← if array then do arrayCells 13 (← take [.lb] t)
    else do objectCells 13 0 (← take [.lc] t)
  let t ← take [id] (← take define (← finish t))
  let (s,t) ← finishLock xs array t
  let t ← take [id] (← tight (← take [.word "return"] t))
  pure (s,← take [.rc] (← finish t))

def family : String → Option Bool
  | "arr" | "agap" => some true
  | "obj" | "ogap" => some false
  | _ => none

abbrev Env := List (String × Seed)

def lookup (x : String) : Env → Option Seed
  | [] => none
  | (k,v)::tail => if x == k then some v else lookup x tail

structure Program where
  env : Env
  rows : List Row
  deriving Repr, Lean.ToExpr

abbrev lex := SmGeneratorSyntax.lex

def scriptRows : Nat → Env → Tokens → Option Program
  | 0,_,_ => none
  | _+1,e,[] => some ⟨e,[]⟩
  | n+1,e,⟨.word "function",_⟩::⟨.word name,_⟩::t => do
    guard ((lookup name e).isNone)
    let (s,t) ← setup (← family name) (← take [.lp,.rp,.lc] t)
    scriptRows n ((name,s)::e) t
  | n+1,e,t => do
    let (r,t) ← SmStrictBehavior.row t
    let p ← scriptRows n e t
    pure {p with rows:=r::p.rows}

def parse (ts : Tokens) := scriptRows (ts.length+1) [] ts

end JsProof.Test262.SmStrictArray
