import Test262SmGeneratedPlan
import Test262TemplateValuesLex

/-!
Use the template scanner for the fixed wrappers, substitution order and no-substitution calls. Validate each callback and its diagnostic. Require explicit commas and dense, nonempty arrays. Restricted arrow productions retain the no-line-terminator condition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGenerated
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

abbrev lex := TemplateValues.lex

namespace Decode
open TemplateValues (Stop)
open TemplateValues.Scanner (boundary)

def segment (head : Bool) (s : Text) (k : Stop) : List Lexeme :=
  [TemplateValues.Scanner.start head,.str s,.str s,boundary k]

def field (pre : Text) (name : String) (post : Text) : List Lexeme :=
  segment true pre .hole ++ [.word name] ++ segment false post .final

def helper : List Lexeme := [.word "function",.word "assertSyntaxError",.lp,.word "code",.rp,.lc]
def alias : List Lexeme := [.word "var",.word "ieval",.eq,.word "eval",.semi]

inductive Style where
  | ordinary | arrow | expression
  deriving DecidableEq

def check (style : Style) (fn arg title : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma] ts
  let t ← if style = .ordinary then take [.word "function",.lp,.rp] t else do
    let start ← tight (← take [.lp,.rp] t)
    take [.arrow] start
  let call := [Lexeme.word fn,.lp,.word arg,.rp]
  let t ← if style = .expression then take call t else take ([.lc] ++ call ++ [.semi,.rc]) t
  take [.comma,.str (ascii title),.plus,.word arg,.rp,.semi] t

def checks (style : Style) (ts : Tokens) : Option Tokens := do
  let generator := decide (style = .expression)
  let arg := if generator then "functionCode" else "code"
  let fn := if generator then "AsyncGenerator" else "Function"
  let t ← check style fn "code" (fn ++ ":") ts
  let t ← check style "eval" arg "eval:" t
  let t ← check style "ieval" arg "indirect eval:" (← take alias t)
  take [.rc] t

def fragment (s : Text) : Option Fragment :=
  [.object .colon,.object .bare,.object .comma,.object .init,
   .expressionBody .statement,.expressionBody .nameless,.expressionBody .named,.valid].find?
      (fun f : Fragment => f.source == s)

def invocation (body : List Lexeme) : List Lexeme :=
  [.word "assertSyntaxError",.lp] ++ body ++ [.rp,.semi]

def array (decode : Text → Option α) : Nat → Tokens → Option (List α × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (s,t) ← textToken ts
    let x ← decode s
    if let some t := take [.rb,.rp,.lc] t then return ([x],t)
    let (xs,t) ← array decode n (← take [.comma] t)
    pure (x::xs,t)

def decl (s : Text) : Option Decl :=
  [.mutable,.lexical,.fixed].find? (fun d : Decl => d.unit == s)

def optional (s : Text) : Option (Option Decl) :=
  if s.isEmpty then some none else (decl s).map some

def head (s : Text) : Option Head :=
  [.binding,.initialized,.pair,.array,.arrayInit,.object,.objectInit].find?
    (fun v : Head => v.unit == s)

def each (keyword varName : String) : List Lexeme :=
  [.word "for",.lp,.word keyword,.word varName,.word "of",.lb]

def binding (e : Edge) := invocation (field [] "decl" (bindingTail e))

def decls (ts : Tokens) : Option (List Decl) := do
  let (ds,t) ← array decl 16 (← take (each "let" "decl") ts)
  let t ← take (binding .colon) t
  let t ← take (binding .bare) t
  let t ← take (binding .comma) t
  let t ← take (binding .init) t
  let [] ← take [.rc] t | none
  pure ds

def samples : Nat → Tokens → Option (List Fragment × List Decl)
  | _,[] => some ([],[])
  | 0,_ => none
  | n+1,ts => do
    if let some t := take [.word "assertSyntaxError",.lp] ts then
      let (s,t) ← TemplateValues.Read.simple t
      let item ← fragment s
      let (xs,ds) ← samples n (← take [.rp,.semi] t)
      return (item::xs,ds)
    pure ([],← decls ts)

def ordinary (ts : Tokens) : Option Program := do
  let t ← take helper ts
  let arrow := (take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,.lp] t).isSome
  let (xs,ds) ← samples 32 (← checks (if arrow then .arrow else .ordinary) t)
  pure (.basic arrow xs ds)

def loop (k : Clause) := invocation (segment true (ascii "for await (") .hole ++
  [.word "decl"] ++ segment false [32] .hole ++ [.word "head"] ++ segment false k.suffix .final)

def generator (ts : Tokens) : Option Program := do
  let t ← tight (← take [.word "var",.word "AsyncGenerator",.eq,.word "async"] ts)
  let t ← take [.word "function",.star,.lp,.rp,.lc,.rc,.dot,.word "constructor",.semi] t
  let t ← take helper t
  let t ← take [.word "var",.word "functionCode",.eq] t
  let t ← take (field (ascii "async function* f() { ") "code" (ascii " }")) t
  let t ← checks .expression (← take [.semi] t)
  let t ← take (invocation (segment true Fragment.noHead.source .final)) t
  let (ds,t) ← array optional 16 (← take (each "var" "decl") t)
  let (hs,t) ← array head 16 (← take (each "var" "head") t)
  let t ← take (loop .classic) t
  let t ← take (loop .forIn) t
  let [] ← take [.rc,.rc] t | none
  pure (.loops ds hs)

end Decode

def parse (ts : Tokens) : Option Program :=
  Decode.ordinary ts <|> Decode.generator ts

end JsProof.Test262.SmGenerated
