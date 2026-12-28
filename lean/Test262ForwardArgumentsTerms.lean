import Test262ForwardArgumentsRun

/-! Scanner for the optional assertion guards. The usual Script scanner
reads comments and quoted strings intact. Only an actual if token and
the contiguous !== and || operators split token groups. The latter two
are distinct from === and && throughout parsing. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ForwardArguments
open JsProof.Test262.Runtime (Tokens Token)
open BoundInvocation (Input Reader scalar)

inductive Marker where
  | start | different | either
  deriving Repr, Lean.ToExpr

abbrev Sections := List (Marker × Tokens)
abbrev Scanned := Tokens × Sections

def push (part : Runtime.Lex.Part) (line : Bool) (s : Scanned) : Scanned :=
  match part with
  | .symbol (.word "if") => ([],(.start,s.1)::s.2)
  | _ => (part.emit line s.1,s.2)

def scan : Nat → Bool → List Char → Option Scanned
  | 0,_,_ => none
  | _+1,_,[] => some ([],[])
  | n+1,_,'!'::'='::'='::cs => do
    let (ts,rest) ← scan n false cs
    return ([],(.different,ts)::rest)
  | n+1,_,'|'::'|'::cs => do
    let (ts,rest) ← scan n false cs
    return ([],(.either,ts)::rest)
  | n+1,line,c::cs => do
    let (part,tail) ← Runtime.Lex.read false line c cs
    let result ← scan n part.after tail
    return push part line result

def lexAll (s : String) : Result Scanned := do
  let cs := bytes s
  let some scanned := scan (cs.length+1) true cs
    | reject "syntax" "unsupported forwarded arguments syntax"
  return scanned

def safeThrow : Tokens → Bool
  | ⟨.word "throw",_⟩ :: ⟨_,true⟩ :: _ => false
  | _ :: rest => safeThrow rest
  | _ => true

theorem throw_gap (line : Bool) (x : Runtime.Lexeme) (rest : Tokens) :
    safeThrow (⟨.word "throw",line⟩ :: ⟨x,true⟩ :: rest) = false := rfl

def atom : Reader Values.Datum
  | .word "void" :: .number 0 :: ts => some (.undef,ts)
  | ts => scalar ts

def items (bracket : Bool) : Nat → Reader (List Values.Datum)
  | 0,_ => none
  | n+1,ts => do
    let (v,tail) ← atom ts
    match tail with
    | .rp :: rest => do guard (!bracket); return ([v],rest)
    | .rb :: rest => do guard bracket; return ([v],rest)
    | .comma :: more =>
      let (values,rest) ← items bracket n more
      return (v::values,rest)
    | _ => none

def argumentsOf : Reader (List Values.Datum)
  | .rp :: ts => some ([],ts)
  | ts => items false 64 ts

def input : Reader Supply
  | .word "arguments" :: ts => some (.outerArgs,ts)
  | .lb :: .rb :: ts => some (.array false [],ts)
  | .lb :: ts => do
    let (args,tail) ← items true 64 ts
    return (.array false args,tail)
  | .word "new" :: .word "Array" :: .lp :: ts => do
    let (args,tail) ← argumentsOf ts
    return (.array true args,tail)
  | .lp :: .word "function" :: .lp :: .rp :: .lc :: .word "return" ::
      .word "arguments" :: .semi :: .rc :: .rp :: .lp :: ts => do
    let (args,tail) ← argumentsOf ts
    return (.carried args,tail)
  | ts => do
    let (d,tail) ← atom ts
    return (.primitive d,tail)

def inputs : Nat → Reader (List Supply)
  | 0,_ => none
  | n+1,ts => do
    let (v,more) ← input ts
    match more with
    | .rp :: .semi :: tail => return ([v],tail)
    | .comma :: rest =>
      let (vs,tail) ← inputs n rest
      return (v::vs,tail)
    | _ => none

end JsProof.Test262.ForwardArguments
