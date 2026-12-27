import Test262ForOfArgumentsChecks

/-!
A noStrict Script may contain a strict function. Read the directive
only in its actual position, and keep *= as a single lexical token.
Every comparison, counter, message and statement terminator is checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Arguments
open JsProof.Test262.Runtime (Lexeme)
open JsProof.Test262.Runtime.Lex (Part)
open AsyncFromSync (take)
open GeneratorMeta (ascii)

def times := Lexeme.word "*="

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '*','='::cs => some (.symbol times,cs)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (p,tail) ← piece line c cs
    let more ← scan n p.after tail
    pure (p.emit line more)

/-- Reject escapes in the body so that an escaped string can never
be mistaken for a Use Strict Directive. -/
def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  if cs.contains '\\' then JsProof.reject "for-of-arguments" "escaped text"
  else match scan (cs.length+1) false cs with
    | some tokens => .ok tokens
    | none => JsProof.reject "for-of-arguments" "unsupported arguments token"

def atom : Reader Atom
  | ⟨.word "NaN",_⟩ :: ts => some (nan,ts)
  | ts => do
    let (v,ts) ← Completions.literal ts
    pure (.primitive v.datum,ts)

def items : Nat → Reader (List Atom)
  | 0,_ => none
  | n+1,ts => do
    let (x,ts) ← atom ts
    if let some tail := take [.comma] ts then
      let (xs,ts) ← items n tail
      pure (x::xs,ts)
    else pure ([x],ts)

def want (ts : Tokens) : Option (Option (List Atom) × Tokens) := do
  if let some t := take [.word "var",.word "expected",.eq,.lb] ts then
    let (xs,ts) ← items 32 t
    pure (some xs,← take [.rb,.semi] ts)
  else pure (none,ts)

def assignments : List Lexeme := [.word "a",.eq,.word "b",.semi,.word "b",.eq,
  .word "c",.semi,.word "c",.eq,.word "i",.semi]

def comparison (rhs : String) : List Lexeme :=
  Completions.same ++ [.word "value",.comma,.word rhs,.lb,.word "i",.rb,.comma,
    .str (ascii "argument at index "),.plus,.word "i",.rp,.semi]

def update : List Lexeme := [.word "arguments",.lb,.word "i",.rb,times,.number 2,.semi]

def read (ts : Tokens) : Option Program := do
  let (goal,ts) ← want ts
  let ts ← initializeVar "i" (.number 0) ts
  let ts ← take [.lp,.word "function",.lp] ts
  let params := take [.word "a",.comma,.word "b",.comma,.word "c"] ts
  let ts ← take [.rp,.lc] (params.getD ts)
  let strict := take [.str (ascii "use strict"),.semi] ts
  let ts ← head "value" "arguments" (strict.getD ts)
  let ts ← if params.isSome then take assignments ts else some ts
  let ts ← take (comparison (if goal.isSome then "expected" else "arguments")) ts
  let ts ← increment "i" ts
  let ts ← if goal.isSome && params.isNone then take update ts else some ts
  let ts ← take [.rc,.rc,.lp] ts
  let (xs,ts) ← items 32 ts
  let ts ← take ([.rp,.rp,.semi] ++ Completions.same ++ [.word "i",.comma]) ts
  let (n,ts) ← smallNumber ts
  let [] ← take [.comma,.str (ascii "Visits all arguments"),.rp,.semi] ts | none
  let call ← match params.isSome,goal with
    | false,none => some (Call.inspect xs)
    | false,some ys => some (.mutate xs ys)
    | true,some ys => do
      let [a,b,c] := xs | none
      pure (.aliasing a b c ys)
    | true,none => none
  pure ⟨strict.isSome,call,n⟩

end JsProof.Test262.ForOf.Arguments
