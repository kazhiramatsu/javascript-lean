import Test262IntlEmptyOptionsLex
import ObjectIntlSubclassKinds

/-!
The derive clause fixes both forwarded parameters and the marker write.
Every assertion must use the expected target and argument order. In the
segment helper a line break after return or before the arrow is illegal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSubclass
open Values Objects


open Intl.Options (ascii)
open PromiseMethod (sameLine take)
abbrev Tokens := Runtime.Tokens
abbrev Program := Intl.Subclass.Kind
abbrev lexAll := IntlEmptyOptions.lexAll

namespace Read
abbrev Words := List Runtime.Lexeme

def cls (k : Program) := "Custom" ++ k.service.name
def suffix : Program → String
  | .relative => "rtf"
  | .list => "lf"
  | .segmenter => "segmenter"
  | .locale => "locale"

def receiver (k : Program) (child : Bool) :=
  if k = .locale then "locale"
  else (if child then "custom_" else "real_") ++ suffix k

def service (k : Program) : Words := [.word "Intl",.dot,.word k.service.name]
def prototype : Words := [.dot,.word "prototype"]

def helper (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "segments",.lp,.word "iterator",.rp,
    .lc,.word "return"] ts
  guard (sameLine t)
  let t ← take [.lb,IntlEmptyOptions.Read.spread,.word "iterator",.rb,.dot,.word "map",
    .lp,.word "result"] t
  guard (sameLine t)
  take [.arrow,.word "result",.dot,.word "segment",.rp,.semi,.rc] t

def parameters : Words := [.lp,.word "locales",.comma,.word "options",.rp]
def definition (k : Program) : Words :=
  [.word "class",.word (cls k),.word "extends"] ++ service k ++ [.lc,.word "constructor"] ++
    parameters ++ [.lc,.word "super"] ++ parameters ++ [.semi,.word "this",.dot,.word "isCustom",
      .eq,.word "true",.semi,.rc,.rc]

def inputs : Program → Words
  | .list => [.word "const",.word "argument",.eq,.lb,.str (ascii "foo"),.comma,.str (ascii "bar"),.rb,.semi]
  | .relative => [.word "const",.word "value",.eq,.number 7,.semi,
      .word "const",.word "unit",.eq,.str (ascii "day"),.semi]
  | .segmenter => [.word "const",.word "value",.eq,.str (ascii "Hello"),.semi]
  | .locale => []

def check (left right : Words) (ts : Tokens) (arrays : Bool := false) : Option Tokens := do
  let name := if arrays then "compareArray" else "sameValue"
  let ⟨.str _,_⟩::t ← take ([.word "assert",.dot,.word name,.lp] ++ left ++ [.comma] ++
    right ++ [.comma]) ts | none
  take [.rp,.semi] t

def build (k : Program) (child : Bool) (ts : Tokens) : Option Tokens := do
  let binder := if k = .locale then "var" else "const"
  let value : Runtime.Lexeme := if k = .locale then .str (ascii "de") else .word "locale"
  let name := receiver k child
  let target : Words := if child then [.word (cls k)] else service k
  let t ← take ([.word binder,.word name,.eq,.word "new"] ++ target ++ [.lp,value,.rp,.semi]) ts
  check [.word name,.dot,.word "isCustom"] [.word (if child then "true" else "undefined")] t

def args : Program → Words
  | .locale => []
  | .list => [.word "argument"]
  | .relative => [.word "value",.comma,.word "unit"]
  | .segmenter => [.word "value"]

def call (k : Program) (child via : Bool) : Words :=
  let arg := args k
  let who := receiver k child
  let method : Words := [.dot,.word k.property]
  let run := if via then service k ++ prototype ++ method ++ [.dot,.word "call",.lp,.word who] ++
      (if arg.isEmpty then [] else [.comma]) ++ arg ++ [.rp]
    else [.word who] ++ method ++ [.lp] ++ arg ++ [.rp]
  if k = .segmenter then [.word "segments",.lp] ++ run ++ [.rp] else run

def comparison (k : Program) (via : Bool) (ts : Tokens) : Option Tokens :=
  let reference := if k = .locale then [.str (ascii "de")] else call k false via
  check (call k true via) reference ts (decide (k = .segmenter))

def parent (who : Words) : Words :=
  [.word "Object",.dot,.word "getPrototypeOf",.lp] ++ who ++ [.rp]

def last (ts : Tokens) : Option Tokens := do
  let k := Intl.Subclass.Kind.segmenter
  let t ← check (parent [.word (cls k)]) (service k) ts
  let t ← check (parent ([.word (cls k)] ++ prototype)) (service k ++ prototype) t
  let t ← check ([.word (receiver k true),.word "instanceof"] ++ service k) [.word "true"] t
  take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.word "function",
    .lp,.rp,.lc,.word (cls k),.lp,.rp,.semi,.rc,.rp,.semi] t

def compare (k : Program) (ts : Tokens) : Option Program := do
  let t ← if k = .segmenter then helper ts else some ts
  let t ← take (definition k) t
  let t ← if k = .locale then some t else do
    let u ← take ([.word "const",.word "locale",.eq,.str (ascii "de"),.semi] ++ inputs k) t
    build k false u
  let t ← build k true t
  let t ← comparison k false t
  let t ← comparison k true t
  let t ← check (parent [.word (receiver k true)]) ([.word (cls k)] ++ prototype) t
  let [] ← (if k = .segmenter then last t else some t) | none
  return k
end Read

def parse (ts : Tokens) : Option Program :=
  Read.compare .locale ts <|> Read.compare .list ts <|> Read.compare .relative ts <|>
    Read.compare .segmenter ts
end JsProof.Test262.IntlSubclass
