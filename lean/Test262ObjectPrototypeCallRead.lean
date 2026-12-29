import Test262ObjectPrototypeCallRun

/-! Only the projected built-ins can be called. All arguments and
messages are literals or references to an established local binding.
The throw production retains the no-LineTerminator restriction. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.ObjectPrototypeCall
open Values
open EnumerateOwnFlag (localName text endAssert)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ProtoRealm.Read (take Reader)

abbrev lexAll := ProtoRealm.lexAll

def root (operation : String) : List Lexeme :=
  [.word "Object",.dot,.word "prototype",.dot,.word operation]

def toStringCall : List Lexeme := [.dot,Lexeme.word "toString",.lp,.rp]
def ditto : List Lexeme := [.word "assert",Lexeme.dot,.word "sameValue",.lp]
def differs : List Lexeme := [.word "assert",Lexeme.dot,.word "notSameValue",.lp]

def bit : Reader Bool
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def primitive : Reader Datum
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.str s,_⟩::t => some (.text s,t)
  | t => do
    let (v,t) ← bit t
    return (.flag v,t)

def remove (ts : Tokens) : Option Program := do
  let call := root "toString"
  let (x,t) ← primitive (← take (differs ++ call ++ [.lp,.rp,.comma]) ts)
  let t ← take ([.word "delete"] ++ call ++ [.semi,.word "try",.lc] ++
    call ++ [.lp,.rp,.semi,.word "throw"]) (← endAssert t)
  let ⟨.word "new",false⟩::t := t | none
  let (_,t) ← text (← take [.word "Test262Error",.lp] t)
  let (e,t) ← localName (← take [.rp,.semi,.rc,.word "catch",.lp] t)
  guard (e != "TypeError")
  let (b,t) ← bit (← take ([.rp,.lc] ++ ditto ++
    [.word e,.word "instanceof",.word "TypeError",.comma]) t)
  let [] ← take [.rc] (← endAssert t) | none
  return .deleted x b

def tagAssertion (x expected : String) (chain : Bool) (ts : Tokens) : Option Tokens := do
  let extra : List Lexeme := if chain then [.dot,.word "valueOf",.lp,.rp] else []
  endAssert (← take (ditto ++ [.word x] ++ extra ++ toStringCall ++ [.comma,.word expected]) ts)

def construct (ts : Tokens) : Option Program := do
  let (ctor,t) ← localName (← take [.word "var"] ts)
  let (x,t) ← localName (← take ([.eq] ++ root "constructor" ++ [.semi,.word "var"]) t)
  let (other,t) ← primitive (← take ([.eq,.word "new",.word ctor,.semi] ++ differs ++
    [.word x,.comma]) t)
  let t ← endAssert (← take (ditto ++ [.word x,.dot,.word "constructor",.comma,.word "Object"])
    (← endAssert t))
  let t ← take [.word "assert",.lp,.bang] t
  let (positive,t) := match take [.bang] t with
    | some t => (true,t)
    | none => (false,t)
  let t ← endAssert (← take (root "isPrototypeOf" ++ [.lp,.word x,.rp]) t)
  let (expected,t) ← localName (← take [.word "var"] t)
  guard ([ctor,x,expected].Nodup)
  let (a,t) ← text (← take [.eq] t)
  let (b,t) ← text (← take [.plus] t)
  let (c,t) ← text (← take [.plus] t)
  let t ← tagAssertion x expected false (← take [.semi] t)
  let [] ← tagAssertion x expected true t | none
  return .construct other positive a b c

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "var",_⟩::_ => construct ts
  | _ => remove ts

end JsProof.Test262.ObjectPrototypeCall
