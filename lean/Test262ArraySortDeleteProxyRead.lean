import Test262ArraySortDeleteSyntax

/-!
The frozen target is distinct from the proxy. Record separate
lists for HasProperty and Delete. Every trap name, receiver binding,
returned Boolean, fallback throw and helper argument is consumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortDelete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader datum)
open Assignments (ascii)
namespace Read
local infixr:65 " +++ " => List.append

def arrayCtor (n : Nat) : Parts := [.word "new",.word "Array",.lp,.decimal n,.rp]

def empty (name : String) : Parts := bind name +++ [.lb,.rb,.semi]

def freeze (t : Tokens) : Option Piece := do
  let t ← take (block "Proxy" +++ bind "holes" +++ call "Object" "freeze" +++ arrayCtor 2 +++ close) t
  let [] ← take (empty "checks" +++ empty "deletions") t | none
  return .freeze

def record (method list : String) : Parts :=
  [.word method,.colon,.word "function",.lp,.word "_target",.comma,.word "key",.rp,.lc] +++
  call list "push" +++ [.word "key"] +++ close

def log (name list value : String) (t : Tokens) : Option Tokens := do
  take [.word value,.semi,.rc] (← returned (← take (record name list) t))

def handler (t : Tokens) : Option Piece := do
  let t ← take (bind "spy" +++ [.word "new",.word "Proxy",.lp,.word "holes",.comma,.lc]) t
  let t ← log "has" "checks" "false" t
  let t ← take [.comma,.word "get",.colon,.word "function",.lp,.word "target",.comma,
    .word "key",.rp,.lc,.word "if",.lp,.word "key"] t
  let t ← returned (← take [.str (ascii "length"),.rp] (← eq3 t))
  let (_,t) ← text (← take (member "target" "length" +++ [.semi] +++ error) t)
  let t ← take [.plus,.word "String",.lp,.word "key",.rp,.rp,.semi,.rc,.comma] t
  let t ← log "deleteProperty" "deletions" "true" t
  let [] ← take [.rc,.rp,.semi] t | none
  return .handler

def more : Nat → Reader (List Datum)
  | 0,_ => none
  | _+1,⟨.rb,_,_⟩::t => some ([],t)
  | n+1,t => do
    let (v,t) ← datum t
    if let ⟨.rb,_,_⟩::rest := t then return ([v],rest)
    let (vs,t) ← more n (← take [.comma] t)
    return (v::vs,t)

def compare (name : String) : Reader (List Datum) := fun t => do
  more 6 (← take (call "assert" "compareArray" +++ [.word name,.comma,.lb]) t)

def label (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.comma] t)
  take close t

def spy (t : Tokens) : Option Piece := do
  let t ← take (borrowed +++ [.word "spy"] +++ close) t
  let (a,t) ← compare "checks" t
  let (b,t) ← compare "deletions" (← label t)
  let (c,t) ← compare "holes" (← label t)
  let (k,t) ← text (← take (close +++ call "assert" "sameValue") t)
  let (.flag yes,t) ← datum (← take [.word "in",.word "holes",.comma] t) | none
  let [⟨.rc,_,_⟩] ← label t | none
  return .spy a b c k yes

end Read
end JsProof.Test262.ArraySortDelete
