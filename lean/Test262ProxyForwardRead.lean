import Test262ProxyForwardRun
import Test262IteratorZipRead

/-!
Parse the trapping call and construct forms. The outer layer
accepts a missing method or an explicit null or undefined value.
ASI at the end of a new Proxy expression is restricted to the next
line's var declaration. All callback parameters are checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyForward
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := IteratorZip.Tokens
def lexAll := IteratorZip.lexAll
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)

namespace Read
open IteratorZip.Read (same compare endObj endCheck decl natural func nonLine)
open KeyedTable.Read (Reader take word Atom text label)
open IteratorStream.Read (list commaList)

def beforeVar (t : Tokens) : Option Tokens := do
  if let some u := take [.semi] t then return u
  let ⟨.word "var",_,true⟩::_ := t | none
  return t

def nullish (name : String) : Reader Entry := fun t => do
  let t ← take [.lc] t
  if let some u := take [.rc] t then return (.absent,u)
  let t ← take [.word name,.colon] t
  let (x,t) ← word t
  let t ← endObj t
  match x with
  | "undefined" => return (.undefined name,t)
  | "null" => return (.null name,t)
  | _ => none

def newProxy (name : String) (t : Tokens) : Option Tokens :=
  do take [.word "new",.word "Proxy",.lp] (← decl name t)

def outerLayer (outer inner method : String) : Reader Entry := fun t => do
  let t ← take [.word inner,.comma] (← newProxy outer t)
  let (e,t) ← nullish method t
  return (e,← take [.rp,.semi] t)

def failure (t : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] (← func t)
  let (_,t) ← text (← take [.word "new",.word "Test262Error",.lp] (← nonLine t))
  take [.rp,.semi,.rc] t

def args : Reader (Nat × Nat) := fun t => do
  let (a,t) ← natural t
  let (b,t) ← natural (← take [.comma] t)
  return ((a,b),t)

def expression (build : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "args",.lb,.decimal 0,.rb,.plus,.word "args",.lb,.decimal 1,.rb]
    (← nonLine t)
  if build then endObj t else return t

def finishTrap (t : Tokens) : Option Tokens := do
  let t ← endObj (← take [.semi,.rc] t)
  take [.rp] t

def directApply : Reader Program := fun t => do
  let t ← take [.lc,.rc,.semi] (← decl "result" t)
  let t ← take [.comma,.lc,.word "apply",.colon,.word "function",.lp,.word "t",.comma,
    .word "c",.comma,.word "args",.rp,.lc,.word "return"] (← failure (← newProxy "p" t))
  let t ← finishTrap (← take [.word "result"] (← nonLine t))
  let t ← same (← take [.semi] t)
  let t ← take [.word "p",.dot,.word "call",.lp,.rp,.comma,.word "result"] t
  return (⟨.saved,.object resultId,none,none⟩,← endCheck t)

def directConstruct : Reader Program := fun t => do
  let t ← take [.comma,.lc,.word "construct",.colon,.word "function",.lp,.word "t",.comma,
    .word "c",.comma,.word "args",.rp,.lc,.word "return"] (← failure (← newProxy "P" t))
  let (k,t) ← natural (← take [.lc,.word "sum",.colon] (← nonLine t))
  let t ← finishTrap (← endObj t)
  let t ← same (← take [.semi] t)
  let ((a,b),t) ← args (← take [.lp,.word "new",.word "P",.lp] t)
  let (sum,t) ← natural (← take [.rp,.rp,.dot,.word "sum",.comma] t)
  return (⟨.constant a b k,num sum,none,none⟩,← endCheck t)

def capture (t : Tokens) : Option Tokens := do
  let t ← take [.rc,.comma,.lc,.word "apply",.colon,.word "function",.lp,.word "_target",
    .comma,.word "context",.comma,.word "args",.rp,.lc,.word "calls"]
    (← func (← newProxy "target" t))
  let t ← take [.semi,.word "_context",.eq,.word "context",.semi,.word "return"]
    (← KeyedScan.postfixInc t)
  beforeVar (← finishTrap (← expression false t))

def captureNew (t : Tokens) : Option Tokens := do
  let t ← take [.comma,.lc,.word "construct",.colon,.word "function",.lp,.word "_Target",
    .comma,.word "args",.comma,.word "NewTarget",.rp,.lc,.word "calls",.word "+=",
    .decimal 1,.semi,.word "_NewTarget",.eq,.word "NewTarget",.semi,.word "return"]
    (← failure (← newProxy "Target" t))
  let t ← take [.lc,.word "sum",.colon] (← nonLine t)
  beforeVar (← finishTrap (← expression true t))

def nestedCall : Reader Source := fun t => do
  let (e,t) ← outerLayer "p" "target" "apply" (← capture t)
  let t ← take [.lc,.rc,.semi] (← decl "context" t)
  let ((a,b),t) ← args (← take [.word "p",.dot,.word "call",.lp,.word "context",.comma]
    (← decl "res" t))
  return (.total false e a b,← take [.rp,.semi] t)

def nestedNew : Reader Source := fun t => do
  let (e,t) ← outerLayer "P" "Target" "construct" (← captureNew t)
  let t ← take [.rc,.semi] (← func (← decl "NewTarget" t))
  let ((a,b),t) ← args (← take [.word "Reflect",.dot,.word "construct",.lp,.word "P",
    .comma,.lb] (← decl "obj" t))
  return (.total true e a b,← take [.rb,.comma,.word "NewTarget",.rp,.semi] t)

def tracked : Reader Program := fun t => do
  let t ← take [.decimal 0,.semi,.word "var"] (← decl "calls" t)
  let (binding,t) ← word t
  let t ← take [.semi] t
  let (src,t) ← match binding with
    | "_context" => nestedCall t
    | "_NewTarget" => nestedNew t
    | _ => none
  let (count,t) ← natural (← take [.word "calls",.comma] (← same t))
  let expected := if src.build then "NewTarget" else "context"
  let t ← take [.word binding,.comma,.word expected] (← same (← endCheck t))
  let t ← same (← endCheck t)
  let t ← if src.build then take [.word "obj",.dot,.word "sum",.comma] t
    else take [.word "res",.comma] t
  let (sum,t) ← natural t
  let saved := if src.build then otherId else contextId
  return (⟨src,num sum,some count,some (.object saved)⟩,← endCheck t)

end Read

def parse (t : Tokens) : Option Program := do
  let (p,[]) ← Read.directApply t <|> Read.directConstruct t <|> Read.tracked t | none
  return p
end JsProof.Test262.ProxyForward
