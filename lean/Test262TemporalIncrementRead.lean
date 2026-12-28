import Test262TemporalIncrementExpr

/-!
Read each assertion independently. Reuse a shared option object only when an explicit spread refers back to its original declaration. All rows must call the same method on the same operands.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrement
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)

abbrev Tokens := TemporalLex.Tokens
open TemporalLex (take word string Reader)
open TemporalConstruct (Input construct)

-- Keep numeric exponents and the spread punctuator contiguous. Neither
-- synthetic word can be introduced by an ordinary identifier in this grammar.
def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'1'::'e'::'9'::t => do
    guard (!t.head?.any idPart && t.head? != some '\\')
    return ⟨.js (.word "#billion"),line⟩ :: (← scan fuel false t)
  | fuel+1,line,'.'::'.'::'.'::t => do
    return ⟨.js (.word "#spread"),line⟩ :: (← scan fuel false t)
  | fuel+1,line,c::cs => do
    if let some (n,t) := TemporalInvalid.big c cs then
      return ⟨.big n,line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Temporal increment token"

inductive Layout where
  | direct
  | smallest (value : Text)
  | spread (value : Text) (relative : Input)
  deriving Repr, Lean.ToExpr

structure Program where
  first : Fixture
  second : Option Fixture
  receiverFirst : Bool
  op : TemporalInvalid.Op
  layout : Layout
  arguments : List Expr
  deriving Repr, Lean.ToExpr

namespace Read
def value : Reader Expr
  | ⟨.js (.word "NaN"),_⟩::t => some (.nan,t)
  | ⟨.js (.word "Infinity"),_⟩::t => some (.infinity false,t)
  | ⟨.js .minus,_⟩::⟨.js (.word "Infinity"),_⟩::t => some (.infinity true,t)
  | ⟨.js .minus,_⟩::⟨.js (.number n),_⟩::t => some (.natural true n,t)
  | ⟨.js (.number n),_⟩::t => some (.natural false n,t)
  | ⟨.js (.tenths n d),_⟩::t => some (.decimal n d,t)
  | ⟨.js (.word "#billion"),_⟩::⟨.js .plus,_⟩::⟨.js (.number n),_⟩::t =>
    some (.billionPlus n,t)
  | _ => none

def binding (ts : Tokens) : Option (Fixture × Tokens) := do
  if let some t := take [.word "const",.word "instance",.eq] ts then
    let (x,t) ← construct t
    return (⟨"instance",x⟩,← take [.semi] t)
  TemporalOptions.Read.binding ts

def options (ts : Tokens) : Option (Layout × Tokens) := do
  let t ← take [.word "const",.word "options",.eq,.lc,.word "smallestUnit",.colon] ts
  let (u,t) ← string t
  let (inp,t) ← construct (← take [.comma,.word "relativeTo",.colon] t)
  return (.spread u inp,← take [.rc,.semi] t)

def arg (ts : Tokens) : Option (Expr × Tokens) := do
  let (x,t) ← value (← take [.word "roundingIncrement",.colon] ts)
  return (x,← take [.rc,.rp,.rp,.semi] t)

def shape (opt : Option Layout) (ts : Tokens) : Option (Layout × Tokens) := do
  if let some l := opt then
    return (l,← take [.word "#spread",.word "options",.comma] ts)
  if let some t := take [.word "smallestUnit",.colon] ts then
    let (u,t) ← string t
    return (.smallest u,← take [.comma] t)
  return (.direct,ts)

def repeatShape (l : Layout) (ts : Tokens) : Option Tokens :=
  match l with
  | .direct => some ts
  | .smallest u => take [.word "smallestUnit",.colon,.str u,.comma] ts
  | .spread _ _ => take [.word "#spread",.word "options",.comma] ts

def more (a : Fixture) (b : Option Fixture) (first : Bool) (op : TemporalInvalid.Op) (l : Layout) :
    Nat → Tokens → Option (List Expr)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (false,t) ← TemporalInvalid.Read.beginAssert ts | none
    let (f,k,t) ← TemporalOptions.Read.target a b t
    guard (f = first ∧ k = op)
    let (x,t) ← arg (← repeatShape l (← take [.lc] t))
    return x :: (← more a b first op l n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← Read.binding ts
  let second := Read.binding t
  let b := second.map Prod.fst
  let t := (second.map Prod.snd).getD t
  let opt := Read.options t
  let (false,t) ← TemporalInvalid.Read.beginAssert ((opt.map Prod.snd).getD t) | none
  let (first,op,t) ← TemporalOptions.Read.target a b t
  let (l,t) ← Read.shape (opt.map Prod.fst) (← take [.lc] t)
  let (x,t) ← Read.arg t
  return ⟨a,b,first,op,l,x :: (← Read.more a b first op l t.length t)⟩

end JsProof.Test262.TemporalIncrement
