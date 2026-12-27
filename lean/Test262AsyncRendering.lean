import Test262AsyncRenderingClassify

/-!
Complete Script reader for the standalone diagnostics. No theorem in this profile certifies a passing Test262 result. Each diagnosis supplies two admissible, incompatible outcomes for the actual matched script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncRendering
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight)
open AsyncNative (Receiver stringify)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := AsyncFromSync.lexAll

def beginAssertion : List Lexeme := [.word "assertNativeFunction",.lp]

def receiver : List Lexeme :=
  [.word "function",.lp,.rp,.lc,.rc,.dot,.word "bind",.lp,.lc,.rc,.rp]

def bound (ts : Tokens) : Option Program := do
  let [] ← take (beginAssertion ++ receiver ++ [.rp,.semi]) ts | none
  return .bound

def start : Tokens → Option (Bool × Tokens)
  | ⟨.word "async",_⟩ :: rest => do
    let rest ← tight rest
    pure (true,rest)
  | ts => some (false,ts)

def star : Tokens → Bool × Tokens
  | ⟨.star,_⟩ :: ts => (true,ts)
  | ts => (false,ts)

def functionTarget (ts : Tokens) : Option (Target × Tokens) := do
  let (asyn,ts) ← start ts
  let ts ← take [.word "function"] ts
  let (gen,ts) := star ts
  let ts ← take [.lp,.rp,.lc,.rc] ts
  let target := match asyn,gen with
    | false,false => Target.ordinary
    | false,true => .generator
    | true,false => .asyncFn
    | true,true => .asyncGenerator
  return (target,ts)

def methodTarget (ts : Tokens) : Option (Target × Tokens) := do
  let (asyn,ts) ← start (← take [.lc] ts)
  let (gen,ts) := star ts
  guard (!gen || asyn)
  let ts ← take [.word "method",.lp,.rp,.lc,.rc,.rc,.dot,.word "method"] ts
  return (if gen then .asyncGeneratorMethod else if asyn then .asyncMethod else .method,ts)

def target (ts : Tokens) : Option (Target × Tokens) := do
  match ts with
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.arrow,false⟩ :: ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: rest =>
    pure (.arrow,rest)
  | ⟨.lc,_⟩ :: _ => methodTarget ts
  | ⟨.word "class",_⟩ :: ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: rest => pure (.classCtor,rest)
  | _ =>
    match take receiver ts with
    | some rest => pure (.bound,rest)
    | none => functionTarget ts

def proxyStart : List Lexeme :=
  beginAssertion ++ [.word "new",.word "Proxy",.lp]

def proxy (ts : Tokens) : Option Program := do
  let (x,ts) ← target (← take proxyStart ts)
  let ts ← take [.comma,.lc,.rc,.rp,.rp,.semi] ts
  let (y,ts) ← target (← take proxyStart ts)
  guard (decide (x = y))
  let [] ← take [.comma,.lc,.word "apply",.lp,.rp,.lc,.rc,.rc,.rp,
    .dot,.word "apply",.rp,.semi] ts | none
  return .proxy x

def symbols (ts : Tokens) : Option Program := do
  let ts ← take (beginAssertion ++ [.word "RegExp",.dot,.word "prototype",
    .lb,.word "Symbol",.dot,.word "match",.rb,.rp,.semi]) ts
  let [] ← take (beginAssertion ++ [.word "Object",.dot,.word "getOwnPropertyDescriptor",
    .lp,.word "RegExp",.comma,.word "Symbol",.dot,.word "species",.rp,
    .dot,.word "get",.rp,.semi]) ts | none
  return .symbol

def parse (ts : Tokens) : Option Program := bound ts <|> proxy ts <|> symbols ts

def Diagnostic (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    ∀ source prefixed,
      (subjects source prefixed p).map stringify =
        (names prefixed p).map (fun c => AsyncNative.Result.native c.initial) ∧
      (∃ ss, Compatible (names prefixed p) ss ∧ run ss = .done (names prefixed p).length) ∧
      (∃ ss, Compatible (names prefixed p) ss ∧ run ss = .failed 1)

theorem diagnostic {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (strict : Bool) : Diagnostic strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,
   fun s prefixed => ⟨classification p s prefixed,both p prefixed⟩⟩

theorem Diagnostic.no_guarantee {strict effective} (h : Diagnostic strict effective) :
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      ∀ prefixed, ¬(∀ ss, Compatible (names prefixed p) ss →
        run ss = .done (names prefixed p).length) := by
  obtain ⟨ts,p,lex,read,possibilities⟩ := h
  refine ⟨ts,p,lex,read,?_⟩
  intro prefixed all
  obtain ⟨ss,permitted,bad⟩ := (possibilities [] prefixed).2.2
  have e := all ss permitted
  rw [bad] at e
  cases e

end JsProof.Test262.AsyncRendering
