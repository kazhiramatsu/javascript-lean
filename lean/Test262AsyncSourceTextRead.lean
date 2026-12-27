import Test262AsyncSourceTextModel

/-!
Executable Script reader for functions, arrows and dynamic creation. Syntax and assertion strings are read independently. Function bodies are parsed and retained, never invoked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSourceText
open Values (Text)
open JsProof.Test262.Runtime (Lexeme)

def take : List Lexeme → Tokens → Option Tokens
  | [], ts => some ts
  | k :: ks, t :: ts => if t.kind = k then take ks ts else none
  | _, _ => none

def tight : Tokens → Option Tokens
  | t :: ts => if t.line then none else some (t :: ts)
  | [] => none

def literal : Tokens → Option (Text × Tokens)
  | ⟨.str s,_,_,_⟩ :: ts => some (s,ts)
  | _ => none

def claim (ts : Tokens) : Option (Assertion × Tokens) := do
  let ts ← take [.word "assertToStringOrNativeFunction",.lp] ts
  let ⟨.word name,_,_,_⟩ :: ts := ts | none
  let (v,ts) ← literal (← take [.comma] ts)
  let ts ← take [.rp,.semi] ts
  return (⟨name,v⟩,ts)

def claims : Nat → Tokens → Option (List Assertion × Tokens)
  | 0, ts => some ([],ts)
  | n+1, ts => do
    let (a,ts) ← claim ts
    let (rest,ts) ← claims n ts
    return (a :: rest,ts)

def finish (defs : List Binding) (ts : Tokens) (suffixTokens : List Lexeme := []) :
    Option Program := do
  let (as,ts) ← claims defs.length ts
  let [] ← take suffixTokens ts | none
  return ⟨defs,as⟩

def asyncStart : Tokens → Option (Bool × Tokens)
  | ⟨.word "async",_,_,_⟩ :: ts => do
    let ts ← tight ts
    return (true,ts)
  | ts => some (false,ts)

def ordinaryHeader (ts : Tokens) : Option (Flavor × Tokens) := do
  let (asyn,ts) ← asyncStart ts
  let ts ← take [.word "function"] ts
  match ts with
  | ⟨.star,_,_,_⟩ :: rest => pure (if asyn then .asyncGenerator else .generator,rest)
  | _ => pure (if asyn then .asynchronous else .ordinary,ts)

def standard (input : Tokens) (name : List Lexeme) : Option (Text × Tokens) := do
  let (_,ts) ← ordinaryHeader input
  let ts ← take name ts
  let ts ← take [.lp,.word "x",.comma,.word "y",.rp,.lc,.semi,.semi,.rc] ts <|>
    take [.lp,.word "a",.eq,.number 0,.comma,.lc,.word "b",.eq,.number 0,.rc,
          .rp,.lc,.rc] ts
  let source ← capture input ts
  return (source,ts)

def declaration (input : Tokens) : Option Program := do
  let (_,⟨.word name,_,_,_⟩ :: _) ← ordinaryHeader input | none
  guard (name == "f" || name == "g")
  let (s,ts) ← standard input [.word name]
  finish [⟨name,.literal s⟩] ts

/-- ASI is supported only before the second let or the trailing
assertion, neither of which can continue the function expression. -/
def endExpression : Tokens → Option Tokens
  | ⟨.semi,_,_,_⟩ :: ts => some ts
  | t :: ts => if t.line then some (t :: ts) else none
  | [] => none

def expression (input : Tokens) : Option Program := do
  let (s,ts) ← standard (← take [.word "let",.word "f",.eq] input) [.word "F"]
  let (v,ts) ← standard (← take [.word "let",.word "g",.eq] (← endExpression ts)) []
  finish [⟨"f",.literal s⟩,⟨"g",.literal v⟩] (← endExpression ts)

def arrow (name : String) (params body : List Lexeme) (ts : Tokens) :
    Option (Binding × Tokens) := do
  let input ← take [.word "let",.word name,.eq] ts
  let (_,ts) ← asyncStart input
  let rhs ← tight (← take params ts)
  let after ← take (.arrow :: body) rhs
  let src ← capture input after
  let ts ← take [.semi] after
  return (⟨name,.literal src⟩,ts)

def arrows (input : Tokens) : Option Program := do
  let (f,ts) ← arrow "f" [.lp,.word "a",.comma,.word "b",.rp] [.lc,.semi,.rc] input
  let (g,ts) ← arrow "g" [.lp,.rp] [.number 0] ts
  let (h,ts) ← arrow "h" [.word "a"] [.number 0] ts
  finish [f,g,h] ts

/-- Only the literal escape spellings admitted in readUnit are used
here. Separators are mandatory wherever word adjacency could fuse two
IdentifierNames. The resolved names are a, b and c. -/
def separated : Tokens → Option Tokens
  | t :: ts => if t.leading.isEmpty then none else some (t :: ts)
  | [] => none

def escaped (input : Tokens) : Option Program := do
  let ts ← separated (← take [.word "function"] input)
  let ts ← take [.word "\\1",.lp,.word "\\2",.comma,.word "\\3",.rp,.lc,
    .word "\\2",.eq,.word "\\3",.semi,.word "return",.word "b",.semi,.rc] ts
  let source ← capture input ts
  finish [⟨"a",.literal source⟩] ts

/-- Resolve the four constructor expressions in a pristine realm.
There are no parameters with side effects, spread arguments, or
replacement of the constructor properties. -/
def creationStart (ts : Tokens) : Option (String × Flavor × Tokens) := do
  match ts with
  | ⟨.word "async",_,_,_⟩ :: _ =>
    let (k,ts) ← ordinaryHeader ts
    let alias := if k = .asyncGenerator then "AsyncGenerator" else "AsyncFunction"
    let ts ← take [.word "f",.lp,.rp,.lc,.rc,.word "var",.word alias,.eq,.word "f",
      .dot,.word "constructor",.semi,.word "var",.word "g",.eq,.word alias] ts
    pure ("g",k,ts)
  | ⟨.word "let",_,_,_⟩ :: ⟨.word "GeneratorFunction",_,_,_⟩ :: rest =>
    let ts ← take [.eq,.word "Object",.dot,.word "getPrototypeOf",.lp,.word "function",
      .star,.lp,.rp,.lc,.rc,.rp,.dot,.word "constructor",.semi,.word "let",.word "g",
      .eq,.word "GeneratorFunction"] rest
    pure ("g",.generator,ts)
  | _ =>
    let ts ← take [.word "let",.word "f",.eq,.word "Function"] ts
    pure ("f",.ordinary,ts)

def creation (input : Tokens) : Option Program := do
  let (name,k,ts) ← creationStart input
  let (first,ts) ← literal (← take [.lp] ts)
  let (second,ts) ← literal (← take [.comma] ts)
  let (block,ts) ← literal (← take [.comma] ts)
  finish [⟨name,.dynamic ⟨k,first,second,block⟩⟩] (← take [.rp,.semi] ts)

end JsProof.Test262.AsyncSourceText
