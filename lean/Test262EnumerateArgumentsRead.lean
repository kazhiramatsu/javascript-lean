import Test262EnumerateArgumentsRun
import Test262DescriptorArgumentsRead

/-! Simple, distinct formals and scalar actuals. A declaration and
its sole invocation agree on the function name. All captured loop
variables belong to separate Script bindings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.EnumerateArguments
open DescriptorScripts (localName)
open DescriptorScripts.Parser (Tokens Reader formals actualList)

abbrev lexAll := SearchScripts.lexAll

def safe (s : String) : Bool := localName s && s != "eval" && s != "arguments"

def distinct : List String → Bool
  | [] => true
  | k :: ks => safe k && !ks.contains k && distinct ks

structure Declaration where
  name : String
  params : List String
  body : Body

def tests (x : String) : Nat → Reader (List Nat)
  | _, .rp :: rest => some ([],rest)
  | n+1, .logical .andOp :: .word base :: .lb :: .decimal k :: .rb ::
    .word "in" :: .word "arguments" :: tail => do
    guard (x == base && k < Objects.Arrays.maxLength)
    let (indices,rest) ← tests x n tail
    return (k::indices,rest)
  | _,_ => none

def declaration : Reader Declaration
  | .word "function" :: .word name :: .lp :: ts => do
    let (params,.lc :: .word "var" :: .word arr :: .gt :: .word "Object" :: .dot ::
      .word "keys" :: .lp :: .word "arguments" :: .rp :: .semi :: .word "if" :: .lp ::
      .word base :: .dot :: .word "length" :: .gt :: .gt :: .gt :: .decimal n ::
      tail) ← formals ts.length ts | none
    guard (safe name && distinct (arr::params) && arr == base && n ≤ Objects.Arrays.maxLength)
    let (indices,.word "return" :: .word "true" :: .semi :: .rc :: rest) ←
      tests arr tail.length tail | none
    guard (!indices.isEmpty)
    return (⟨name,params,.membership n indices⟩,rest)
  | _ => none

def declarations : Nat → Reader (List Declaration)
  | n+1,.word "function" :: ts => do
    let (d,tail) ← declaration (.word "function" :: ts)
    let (ds,rest) ← declarations n tail
    return (d::ds,rest)
  | _,ts => some ([],ts)

def finish : Tokens → Option Tokens
  | .comma :: .text _ :: .rp :: .semi :: tail | .rp :: .semi :: tail => some tail
  | _ => none

def invocations : List Declaration → Tokens → Option Program
  | [],[] => some []
  | d::ds,.word "assert" :: .lp :: .word fn :: .lp :: ts => do
    guard (fn == d.name)
    let (args,tail) ← actualList ts.length ts
    return ⟨d.params,args,d.body⟩ :: (← invocations ds (← finish tail))
  | _,_ => none

def pushLoop (src tmp : String) : Reader String
  | .word "for" :: .lp :: .word "var" :: .word p :: .word "in" :: .word obj ::
    .rp :: .lc :: .word "if" :: .lp :: .word base :: .dot :: .word "hasOwnProperty" ::
    .lp :: .word name :: .rp :: .rp :: .lc :: .word log :: .dot :: .word "push" ::
    .lp :: .word key :: .rp :: .semi :: .rc :: .rc :: rest => do
    guard (obj == src && base == src && log == tmp && name == p && key == p)
    return (p,rest)
  | _ => none

def compareLoop (tmp arr : String) : Tokens → Option String
  | .word "for" :: .lp :: .word "var" :: .word i :: .word "in" :: .word obj ::
    .rp :: .lc :: .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word left ::
    .lb :: .word a :: .rb :: .comma :: .word right :: .lb :: .word b :: .rb :: ts => do
    guard (obj == arr && left == tmp && right == arr && i == a && i == b)
    let [.rc] ← finish ts | none
    return i
  | _ => none

def escaped : Tokens → Option Program
  | .word "var" :: .word fn :: .gt :: .word "function" :: .lp :: ts => do
    let (params,.lc :: .word "return" :: .word "arguments" :: .semi :: .rc :: .semi ::
      .word "var" :: .word x :: .gt :: .word call :: .lp :: args) ← formals ts.length ts | none
    guard (fn == call && distinct params)
    let (items,.semi :: .word "var" :: .word tmp :: .gt :: .lb :: .rb :: .semi ::
      tail) ← actualList args.length args | none
    let (p,.word "var" :: .word arr :: .gt :: .word "Object" :: .dot :: .word "keys" ::
      .lp :: .word source :: .rp :: .semi :: more) ← pushLoop x tmp tail | none
    let i ← compareLoop tmp arr more
    guard (source == x && distinct [fn,x,tmp,p,arr,i])
    return [⟨params,items,.compareLog⟩]
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (DescriptorScripts.contiguous ts)
  let xs := ts.map Lex.Token.kind
  let (ds,rest) ← declarations 64 xs
  if ds.isEmpty then escaped rest else do
    guard (distinct (ds.map Declaration.name))
    invocations ds rest

end JsProof.Test262.EnumerateArguments
