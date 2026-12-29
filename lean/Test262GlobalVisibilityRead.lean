import Test262GlobalVisibilityRun
import Test262RuntimeLex
import Test262Source

/-!
The outer source and every direct eval are parsed completely. The lexer decodes each quoted string before string concatenation. Only an ASCII eval payload reaches the inner byte lexer. Throw followed by a line break is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalVisibility
open JsProof.Values JsProof.Objects
open JsProof.Objects.ForIn
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens

def lex (body : String) : JsProof.Result Tokens :=
  let input := bytes body
  match Runtime.Lex.scan false (input.length+1) false input with
  | some ts => .ok ts
  | none => reject "global-visibility" "unsupported token"

def take : List Lexeme → Tokens → Option Tokens
  | [],rest => some rest
  | a::as,t::ts => if a = t.lexeme then take as ts else none
  | _,_ => none


def branch : Tokens → Option Tokens
  | ⟨.rp,_⟩::⟨.lc,_⟩::⟨.word "throw",_⟩::⟨.word "new",false⟩::
    ⟨.word "Test262Error",_⟩::⟨.lp,_⟩::⟨.str _,_⟩::⟨.rp,_⟩::⟨.semi,_⟩::⟨.rc,_⟩::rest =>
    some rest
  | _ => none

def probe (loop : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let rest ← take [.word "if",.lp] ts
  match loop,rest with
  | true,⟨.word "x",_⟩::⟨.same,_⟩::⟨.str k,_⟩::tail => return (k,← branch tail)
  | false,⟨.word name,_⟩::⟨.same,_⟩::⟨.word "null",_⟩::tail =>
    return (ascii name,← branch tail)
  | _,_ => none

def probes (loop : Bool) : Nat → Tokens → Option (List Text × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (k,tail) ← probe loop ts
    match loop,tail with
    | true,⟨.word "else",_⟩::more =>
      let (ks,rest) ← probes true n more
      return (k::ks,rest)
    | false,⟨.word "if",_⟩::_ =>
      let (ks,rest) ← probes false n tail
      return (k::ks,rest)
    | _,_ => some ([k],tail)

def collect (frame : Frame) (ts : Tokens) : Option (Bool × List Text) := do
  match frame,ts with
  | .called,_ =>
    let (keys,rest) ← probes false (ts.length+1) ts
    let [] ← take [.rc,.word "test",.lp,.rp,.semi] rest | none
    return (false,keys)
  | _,⟨.word "for",_⟩::tail =>
    let inside ← take [.lp,.word "var",.word "x",.word "in",.word "this",.rp,.lc] tail
    let (keys,[⟨.rc,_⟩]) ← probes true (ts.length+1) inside | none
    return (true,keys)
  | _,_ =>
    let (keys,rest) ← probes false (ts.length+1) ts
    match rest with
    | [] | [⟨.semi,_⟩] => some (false,keys)
    | _ => none

def body (frame : Frame) (ts : Tokens) : Option Program := do
  let (loop,keys) ← collect frame ts
  return ⟨frame,loop,keys⟩

def strings : Tokens → Option (Text × Tokens)
  | ⟨.str s,_⟩::⟨.plus,_⟩::more => do
    let (t,rest) ← strings more
    return (s ++ t,rest)
  | ⟨.str s,_⟩::⟨.semi,_⟩::rest => some (s,rest)
  | _ => none

def evalSource (ts : Tokens) : Option Text := do
  let init ← take [.word "var",.word "evalStr",.eq] ts
  let (src,rest) ← strings init
  let [] ← take [.word "eval",.lp,.word "evalStr",.rp,.semi] rest | none
  return src

def decode (src : Text) : Option Tokens := do
  guard (src.all (fun u => u < 128))
  let input := src.map Char.ofNat
  Runtime.Lex.scan false (input.length+1) false input

def direct (ts : Tokens) : Bool :=
  match ts with
  | ⟨.word "var",_⟩::_ => true
  | _ => false

def declares : Tokens → Bool
  | ⟨.word "function",_⟩::_ => true
  | _ => false

def prefixFrame (ts : Tokens) : Option (Frame × Tokens) :=
  if declares ts then do
    let inside ← take [.word "function",.word "test",.lp,.rp,.lc] ts
    return (.called,inside)
  else some (.script,ts)

def unwrap (ts : Tokens) : Option (Frame × Tokens) :=
  if direct ts then do
    let src ← evalSource ts
    let inner ← decode src
    return (.direct src,inner)
  else prefixFrame ts

def parse (ts : Tokens) : Option Program := do
  let (f,t) ← unwrap ts
  body f t

end JsProof.Test262.GlobalVisibility
