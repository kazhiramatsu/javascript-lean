import Test262IntlGroupingProgram
import Test262IntlSignSyntax

/-!
Observe each assignment to the same var binding. Require matching locales
and the complete list of source arguments, options and diagnostics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlGrouping
open Values Objects


open Intl.Grouping
open Intl.Options (ascii)
open PromiseMethod (take Reader)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlSign.lexAll

namespace Read
abbrev Words := IntlSign.Read.Words
abbrev literal := IntlSign.Read.literal

def option : Setting → Words
  | .omitted => []
  | .enabled => [.word "useGrouping",.colon,.word "true"]
  | .disabled => [.word "useGrouping",.colon,.word "false"]
  | .always => [.word "useGrouping",.colon,literal "always"]
  | .min2 => [.word "useGrouping",.colon,literal "min2"]
  | .compact => [.word "notation",.colon,literal "compact"]

def message : Setting → String
  | .omitted => "(omitted)"
  | .enabled => "true"
  | .disabled => "false"
  | .always => "\"always\""
  | .min2 => "\"min2\""
  | .compact => "notation: \"compact\""

def create : Words := [.word "nf",.eq,.word "new",.word "Intl",.dot,.word "NumberFormat",.lp]

def answers (x : Setting) : List Amount → Reader (List Text)
  | [],ts => some ([],ts)
  | a::args,ts => do
    let head ← take [.word "assert",.dot,.word "sameValue",.lp,.word "nf",.dot,
      .word "format",.lp,.number a.units,.rp,.comma] ts
    let (v,t) ← IntlSign.Read.text head
    let after ← take [.comma,literal (message x),.rp,.semi] t
    let (vs,tail) ← answers x args after
    return (v::vs,tail)

def batches (p : Place) : List Setting → Reader (List Text)
  | [],ts => some ([],ts)
  | x::xs,ts => do
    let head ← take (create ++ [literal p.code,.comma,.lc] ++ option x ++ [.rc,.rp,.semi]) ts
    let (values,t) ← answers x (calls p x) head
    let (rest,tail) ← batches p xs t
    return (values ++ rest,tail)
end Read

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "nf",.semi] ts
  let (locale,more) ← IntlSign.Read.text (← take Read.create t)
  let p ← site locale
  let h ← take [.comma,.lc] more
  let extended := match h with | ⟨.rc,_⟩::_ => false | _ => true
  let (xs,[]) ← Read.batches p (sequence extended) t | none
  return ⟨p,extended,xs⟩

end JsProof.Test262.IntlGrouping
