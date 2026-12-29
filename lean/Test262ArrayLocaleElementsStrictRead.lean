import Test262ArrayLocaleLex
import Test262ObjectLocaleReceivers

/-!
Only the two strict function bodies that return typeof this or
capture it in a getter are admissible. Both the separator expression and
the exact two operands of the subsequent comparison are checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleElements
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Strict
open ProtoRealm.Read (take)
open GeneratorMeta (ascii)

abbrev Tokens := Runtime.Tokens
def lexAll := ArrayLocaleLex.lexAll

inductive Program where
  | method
  | getter (binding : String)
  deriving Repr, Lean.ToExpr

def Program.update : Program → ObjectLocale.Patch
  | .method => .method
  | .getter x => .getter x

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "listSeparator",.eq,.lb,.str [],.comma,.str [],.rb,
    .dot,.word "toLocaleString",.lp,.rp,.semi] ts
  let (.update p,t) ← ObjectLocale.Read.patch t | none
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.lb,.word "true",.comma,
    .word "false",.rb,.dot,.word "toLocaleString",.lp,.rp,.comma,.lp] t
  let [] ← take [.str (ascii "boolean"),.plus,.word "listSeparator",.plus,
    .str (ascii "boolean"),.rp,.rp,.semi] t | none
  match p with
  | .method => return .method
  | .getter x => return .getter x
  | .primitive _ => none

end Strict
end JsProof.Test262.ArrayLocaleElements
