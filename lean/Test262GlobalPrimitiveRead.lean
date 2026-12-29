import Test262GlobalPrimitiveRun
import Test262GlobalVisibilityRead

/-!
The only additional lexical production is a contiguous !==. All comparisons, variable names, object accesses, argument counts, strict callbacks and diagnostic branches are consumed before accepting a test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalPrimitive
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey Store)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GlobalVisibility (take)

def read (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '!', '='::'='::rest => some (.symbol (.word "!=="),rest)
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (part,tail) ← read line c cs
    let rest ← scan n part.after tail
    return part.emit line rest

def lex (s : String) : Result Tokens :=
  let input := bytes s
  match scan (input.length+1) false input with
  | none => reject "global-primitive" "unsupported token"
  | some ts => .ok ts

def name (k : Text) : Option Name :=
  if k = ascii "Infinity" then some .infinity
  else if k = ascii "NaN" then some .nan
  else if k = ascii "undefined" then some .undef
  else none

def string : Tokens → Option (Text × Tokens)
  | ⟨.str v,_⟩::rest => some (v,rest)
  | _ => none

def numberLit : Tokens → Option (Nat × Tokens)
  | ⟨.number n,_⟩::rest => some (n,rest)
  | _ => none

def boolean : Tokens → Option (Bool × Tokens)
  | ⟨.word "false",_⟩::rest => some (false,rest)
  | ⟨.word "true",_⟩::rest => some (true,rest)
  | _ => none

def message (ts : Tokens) : Option Tokens := do
  let rest ← take [.comma] ts
  let (_,more) ← string rest
  take [.rp,.semi] more

def start (payload : List Lexeme) (ts : Tokens) :=
  take ([.word "assert",.dot,.word "sameValue",.lp] ++ payload ++ [.comma]) ts

def field (f : Field) (ts : Tokens) : Option (Bool × Tokens) := do
  let rest ← start [.word "desc",.dot,.word f.label] ts
  let (v,more) ← boolean rest
  return (v,← message more)

def fields (ts : Tokens) : Option Program := do
  let rest ← take [.word "var",.word "desc",.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",
    .lp,.word "this",.comma] ts
  let (k,after) ← string rest
  let x ← name k
  let (w,s) ← field .writable (← take [.rp,.semi] after)
  let (e,t) ← field .enumerable s
  let (c,[]) ← field .configurable t | none
  return .fields x w e c

def predicate (op : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let first ← start [.word op,.lp,.word "Infinity",.rp] ts
  let (out,rest) ← boolean first
  return (out,← message rest)

def infinity (ts : Tokens) : Option Program := do
  let first ← start [.word "typeof",.lp,.word "Infinity",.rp] ts
  let (tag,rest) ← string first
  let (finite,t) ← predicate "isFinite" (← message rest)
  let (nan,u) ← predicate "isNaN" t
  let expected ← start [.word "Infinity"] u
  let [] ← message (← take [.word "Number",.dot,.word "POSITIVE_INFINITY"] expected) | none
  return .infinity tag finite nan

def refused : Tokens → Option Program
  | ⟨.word n,_⟩::⟨.eq,_⟩::⟨.word "true",_⟩::⟨.semi,_⟩::tail => do
    let x ← name (ascii n)
    let rest ← take [.word "assert",.dot,.word "notSameValue",.lp,.word "typeof",.lp,.word n,
      .rp,.comma] tail
    let (tag,more) ← string rest
    let [] ← message more | none
    return .refused x tag
  | _ => none

def removed (ts : Tokens) : Option Program := do
  let ⟨.word n,_⟩::⟨.comma,_⟩::rest ←
    take [.word "assert",.dot,.word "sameValue",.lp,.word "delete"] ts | none
  let x ← name (ascii n)
  let (ans,more) ← boolean rest
  let [] ← message more | none
  return .removed x ans

def hidden (ts : Tokens) : Option Program := do
  let rest ← take [.word "for",.lp,.word "var",.word "prop",.word "in",.word "this",.rp,.lc] ts
  match rest with
  | ⟨.word "if",_⟩::⟨.lp,_⟩::⟨.word "prop",_⟩::⟨.same,_⟩::⟨.str k,_⟩::tail =>
    let [⟨.rc,_⟩] ← GlobalVisibility.branch tail | none
    return .hidden (← name k)
  | _ =>
    let probe ← take [.word "assert",.dot,.word "notSameValue",.lp,.word "prop",.comma] rest
    let (k,after) ← string probe
    let [⟨.rc,_⟩] ← message after | none
    return .hidden (← name k)

def missing (ts : Tokens) : Option Program := do
  let (v,rest) ← numberLit (← take [.word "undefined",.eq] ts)
  let first ← start [.word "typeof",.word "undefined"] (← take [.semi] rest)
  let (tag,more) ← string first
  let tail ← take [.word "var",.word "nosuchproperty",.semi] (← message more)
  let last ← start [.word "nosuchproperty"] tail
  let [] ← message (← take [.word "undefined"] last) | none
  return .missing v tag

def chained (ts : Tokens) : Option Program := do
  let left ← take [.word "var",.word "newProperty",.eq,.word "undefined",.eq] ts
  let (v,last) ← numberLit left
  let (expected,tail) ← numberLit (← start [.word "newProperty"] (← take [.semi] last))
  let [] ← message tail | none
  return .chain v expected

def through (ts : Tokens) : Option Program := do
  let place : List Lexeme := [.word "global",.lb,.str (ascii "undefined"),.rb]
  let voidZero : List Lexeme := [.word "void",.number 0,.rp,.semi]
  let rest ← take ([.word "var",.word "global",.eq,.word "this",.semi,.word "assert",.dot,
    .word "throws",.lp,.word "TypeError",.comma,.word "function",.lp,.rp,.lc] ++ place ++ [.eq]) ts
  let (v,more) ← numberLit rest
  let prop ← start place (← take [.semi,.rc,.rp,.semi] more)
  let last ← start [.word "undefined"] (← take voidZero prop)
  let [] ← take voidZero last | none
  return .throughAlias v

def fails (actual : List Lexeme) : Tokens → Option Tokens
  | ⟨.rp,_⟩::⟨.lc,_⟩::⟨.word "throw",_⟩::⟨.word "new",false⟩::
    ⟨.word "Test262Error",_⟩::⟨.lp,_⟩::⟨.str _,_⟩::⟨.plus,_⟩::⟨.lp,_⟩::tail =>
    take (actual ++ [.rp,.rp,.semi,.rc]) tail
  | _ => none

def cond (actual : List Lexeme) := take ([.word "if",.lp] ++ actual ++ [.word "!=="])

def deleted (ts : Tokens) : Option Program := do
  let lhs : List Lexeme := [.word "delete",.word "undefined"]
  let (ans,tail) ← boolean (← cond lhs ts)
  let [] ← fails lhs tail | none
  return .removed .undef ans

def evaluated (ts : Tokens) : Option Program := do
  let tag : List Lexeme := [.word "typeof",.lp,.word "undefined",.rp]
  let undef : List Lexeme := [.word "undefined"]
  let (expected,more) ← string (← cond tag ts)
  let middle ← cond undef (← fails tag more)
  let last ← cond undef (← fails undef (← take [.word "void",.number 0] middle))
  let (source,tail) ← string (← take [.word "eval",.lp] last)
  let [] ← fails undef (← take [.rp] tail) | none
  return .evaluated expected source

def parse : Tokens → Option Program
  | ts@(⟨.word "var",_⟩::⟨.word "desc",_⟩::_) => fields ts
  | ts@(⟨.word "var",_⟩::⟨.word "global",_⟩::_) => through ts
  | ts@(⟨.word "var",_⟩::_) => chained ts
  | ts@(⟨.word "for",_⟩::_) => hidden ts
  | ts@(⟨.word "if",_⟩::_) => deleted ts <|> evaluated ts
  | ts@(⟨.word "assert",_⟩::_) => removed ts <|> infinity ts
  | ts => refused ts <|> missing ts

end JsProof.Test262.GlobalPrimitive
