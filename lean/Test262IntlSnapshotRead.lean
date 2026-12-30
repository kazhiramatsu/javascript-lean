import Test262IntlSnapshotNames
import Test262PromiseMethodLex

/-!
Only literal option bags and fixed empty-argument calls. Compare
the two distinct bindings in the caching program. Check each
descriptor's tested key, value, flags and receiver in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSnapshot
open Values Objects


open Intl.Snapshot
open Intl.Options (ascii)
open PromiseMethod (Reader take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

structure Program where
  family : Family
  properties : Bool
  deriving Repr, Lean.ToExpr

namespace Read
abbrev Words := List Runtime.Lexeme

def code : String → Option Family
  | "ListFormat" => some .list
  | "RelativeTimeFormat" => some .relative
  | "Segmenter" => some .segmenter
  | _ => none

def receiver (f : Family) (custom : Bool) :=
  match f with
  | .list => "lf"
  | .relative => "rtf"
  | .segmenter => if custom then "rtf" else "s"

def call (name target : String) : Words :=
  [.word "const",.word target,.eq,.word name,.dot,.word "resolvedOptions",.lp,.rp,.semi]

def pair (name : String) (ts : Tokens) : Option Bool := do
  let t ← take ([.rp,.semi] ++ call name "options1" ++ call name "options2") ts
  let ⟨.str _,_⟩::t ← take [.word "assert",.dot,.word "notSameValue",.lp,.word "options1",
    .comma,.word "options2",.comma] t | none
  let [] ← take [.rp,.semi] t | none
  return false

def options : List (String × String) → Words
  | [] => []
  | (k,v)::rest =>
    let tail := if rest.isEmpty then [] else [Runtime.Lexeme.comma]
    [.str (ascii k),.colon,.str (ascii v)] ++ tail ++ options rest

def props : Tests → Words
  | [] => []
  | (k,v)::rest =>
    let arg : Words := match v with
      | none => [.word "undefined"]
      | some x => [.lc,.word "value",.colon,.str (ascii x),.comma,
          .word "writable",.colon,.word "true",.comma,.word "enumerable",.colon,.word "true",
          .comma,.word "configurable",.colon,.word "true",.comma,.rc]
    [.word "verifyProperty",.lp,.word "options",.comma,.str (ascii k),.comma] ++
      arg ++ [.rp,.semi] ++ props rest

def probes (f : Family) (name : String) (ts : Tokens) : Option Bool := do
  let t ← take ([.comma,.lc] ++ options f.supplied ++ [.rc,.rp,.semi] ++ call name "options") ts
  let ⟨.str _,_⟩::t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.word "options",.rp,.comma,.word "Object",.dot,
    .word "prototype",.comma] t | none
  let [] ← take ([.rp,.semi] ++ props (proposals f)) t | none
  return true

end Read

def parse (ts : Tokens) : Option Program := do
  let ⟨.word name,_⟩::t ← take [.word "const"] ts | none
  let ⟨.word service,_⟩::t ← take [.eq,.word "new",.word "Intl",.dot] t | none
  let f ← Read.code service
  let t ← take [.lp,.str (ascii "en-us")] t
  let custom ← Read.pair name t <|> Read.probes f name t
  guard (name = Read.receiver f custom)
  return ⟨f,custom⟩
end JsProof.Test262.IntlSnapshot
