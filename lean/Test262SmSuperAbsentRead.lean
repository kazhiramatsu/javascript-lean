import Test262SmSuperDeleteElem
import Test262SmTargetCallRead
import ObjectInvoke

/-!
Read complete missing-member scripts. Carry the local computed property key and the array's actual entry to the execution check. No inherited intrinsic name is admitted as absent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperAbsent
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)

def unequal := Lexeme.word "#!=="
def piece (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '!','='::'='::more => some (.symbol unequal,more)
  | _,_ => SmTargetCall.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

-- Each admitted key is absent from the pristine Object.prototype.
inductive Missing where
  | foo | prop | actual | absent
  deriving Lean.ToExpr

def Missing.name : Missing → String
  | .foo => "foo" | .prop => "prop" | .actual => "actual" | .absent => "absent"

def candidate (s : String) : Option Missing :=
  match s with
  | "foo" => some .foo | "prop" => some .prop | "actual" => some .actual
  | "absent" => some .absent
  | _ => none

def literal (s : Text) : Option Missing :=
  if s = ascii "foo" then some .foo else if s = ascii "prop" then some .prop
  else if s = ascii "actual" then some .actual else if s = ascii "absent" then some .absent
  else none

def identifier (ts : Tokens) : Option (Missing × Tokens) := do
  let (s,t) ← cls ts
  pure (← candidate s,t)

inductive Program where
  | chain (field : Missing) (last : String)
  | calls (name : String) (classKey named localKey : Missing)
  | getter (name : String) (field : Missing) (index : Text)
  deriving Lean.ToExpr

def endMethod (t : Tokens) := do take [.rc,.rc] (← finish t)
def callback (t : Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] t
  take [.arrow] (← tight t)
def endCall (ts : Tokens) := do finish (← take [.lp,.rp,.rp] ts)

def chain (t : Tokens) : Option Program := do
  let (k,t) ← identifier (← take [.word "o",.eq,.lc,.word "access",.lp,.rp,.lc,.word "super",.dot] t)
  let (last,t) ← cls (← take [.dot] t)
  let [] ← finish (← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "o",.dot,.word "access",.rp] (← finish (← endMethod t))) | none
  pure (.chain k last)

def header (t : Tokens) (obj name : String) :=
  take [.word "var",.word obj,.eq,.lc,.word name,.lp,.rp,.lc] t

def close (t : Tokens) (obj name : String) := do
  let t ← finish (← endMethod (← take [.lp,.rp] t))
  endCall (← take [.word obj,.dot,.word name] (← callback t))

def calls (t : Tokens) : Option Program := do
  let (name,t) ← cls t
  guard (name != "ol" && name != "olElem" && name != "constructor")
  let (s,t) ← textToken (← take [.lc,.word "constructor",.lp,.rp,.lc,.word "super",.lb] t)
  let first ← literal s
  let t ← endMethod (← take [.rb,.lp,.rp] t)
  let t ← endCall (← take [.word "new",.word name] (← callback t))
  let (second,t) ← identifier (← take [.word "super",.dot] (← header t "ol" name))
  let t ← header (← close t "ol" name) "olElem" name
  let (s,t) ← textToken (← take [.word "var",.word "prop",.eq] t)
  let t ← take [.word "super",.lb,.word "prop",.rb] (← finish t)
  let [] ← close t "olElem" name | none
  pure (.calls name first second (← literal s))

def getter (name : String) (t : Tokens) : Option Program := do
  guard (!["tokenCodes","arr","i","e"].contains name)
  let t ← finish (← take [.lp,.rp] t)
  let (field,t) ← identifier (← take [.word "function",.word name,.lp,.rp,.lc,.word "var",
    .word "tokenCodes",.eq,.lc,.word "get",.word "try",.lp,.rp,.lc,.word "try",.lc,
    .word "super",.dot] t)
  let t ← finish (← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.rc,.rc,.rc]
    (← finish (← take [.lp,.rp] t)))
  let (s,t) ← textToken (← take [.word "var",.word "arr",.eq,.lb] t)
  let t ← finish (← take [.comma,.rb] t)
  let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",
    SmStrictRebind.less,.word "arr",.dot,.word "length",.semi,.word "i"] t
  let [] ← take [.increment,.rp,.lc,.word "if",
    .lp,.word "tokenCodes",.lb,.word "arr",.lb,.word "i",.rb,.rb,unequal,.word "i",.rp,.lc,.rc,
    .semi,.rc,.rc] (← tight t) | none
  pure (.getter name field s)

def parse : Tokens → Option Program
  | ⟨.word "var",_⟩::t => chain t
  | ⟨.word "class",_⟩::t => calls t
  | ts => do
    let (name,t) ← cls ts
    getter name t

end JsProof.Test262.SmSuperAbsent
