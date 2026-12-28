import Test262TryReceiverCheck
import Test262AsyncFromSyncSyntax
import Test262GlobalNames

/-!
Sloppy ordinary functions with a single this property write. A fresh property name is shared by the write and observation. A replacement must be assigned to the catch variable before the bare call. The local-binding form reads the same name before, during and after the catch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryReceiver
open AsyncFromSync (Tokens take start tight textToken)
open JsProof.Values (Text)

abbrev lex := AsyncFromSync.lexAll
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def permitted : List Char → Bool
  | '_'::'1'::'2'::'_'::_ | 'x'::'_'::_ => true
  | _ => false

def name : Reader String
  | ⟨.word x,_⟩::ts => do
    guard (Realm.scriptIdentifier x && permitted (bytes x))
    pure (x,ts)
  | _ => none

def member : Reader Write := fun ts => do
  let (id,ts) ← name (← take [.lc,.word "this",.dot] ts)
  let (value,ts) ← textToken (← take [.eq] ts)
  pure (⟨id,value⟩,← take [.semi,.rc] ts)

def functionValue : Reader Write := fun ts => do
  member (← take [.word "function",.lp,.rp] ts)

def testMethod : Reader Write := fun ts => do
  let ts ← take [.word "var",.word "obj",.eq,.lc,.rc,.semi,.word "obj",.dot,
    .word "test",.eq] ts
  let (w,ts) ← functionValue ts
  pure (w,← take [.semi] ts)

def catchBlock := take [.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc]
def begin (ts : Tokens) := do start "throw" (← take [.word "try",.lc] ts)
def invoke := take [.word "e",.lp,.rp,.semi]
def openIife := take [.lp,.word "function",.lp,.rp,.lc]
def closeIife := take [.rc,.rp,.lp,.rp,.semi]

def localProbe (target x : String) : Reader Text := fun ts => do
  let (v,ts) ← textToken (← take [.word target,.eq,.lp,.word x,.same] ts)
  pure (v,← take [.rp,.semi] ts)

def startResult (flag : String) := take [.word "var",.word flag,.eq,.word "false",.semi]

def assertFlag (flag : String) (ts : Tokens) := do
  let (_,ts) ← textToken (← take [.word "assert",.lp,.word flag,.comma] ts)
  take [.rp,.semi] ts

def localScript (ts : Tokens) : Option Program := do
  let ts ← startResult "res1" ts
  let ts ← startResult "res2" ts
  let ts ← openIife (← startResult "res3" ts)
  let (x,ts) ← name (← take [.word "var"] ts)
  let (initial,ts) ← textToken (← take [.eq] ts)
  let (w,ts) ← member (← take [.semi,.word "function",.word "foo",.lp,.rp] ts)
  guard (w.name = x)
  let ts ← catchBlock (← take [.word "foo"] (← begin ts))
  let (a,ts) ← localProbe "res1" x ts
  let (b,ts) ← localProbe "res2" x (← invoke ts)
  let (c,ts) ← localProbe "res3" x (← take [.rc] ts)
  let ts ← assertFlag "res1" (← closeIife ts)
  let ts ← assertFlag "res2" ts
  let [] ← assertFlag "res3" ts | none
  pure ⟨.localName initial a b c,w,w.value⟩

def operand : Reader (Source × Write) := fun ts => do
  if let some (w,ts) := testMethod ts then
    let ts ← catchBlock (← take [.word "obj",.dot,.word "test"] (← begin ts))
    return ((.method,w),ts)
  let (w,ts) ← functionValue (← begin ts)
  let ts ← catchBlock ts
  if let some (replacement,ts) := testMethod ts then
    guard (replacement.name = w.name)
    let ts ← take [.word "e",.eq,.word "obj",.dot,.word "test",.semi] ts
    return ((.replace replacement,w),ts)
  pure ((.direct,w),ts)

def globalScript (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "global",.eq,.word "this",.semi,
    .word "var",.word "result",.semi] ts
  let ((source,w),ts) ← operand (← openIife ts)
  let ts ← take [.word "result",.eq,.word "global",.dot,.word w.name,.semi,.rc] (← invoke ts)
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.comma] (← closeIife ts)
  let (want,ts) ← textToken ts
  let (_,ts) ← textToken (← take [.comma] ts)
  let [] ← take [.rp,.semi] ts | none
  pure ⟨source,w,want⟩

def parse (ts : Tokens) : Option Program := localScript ts <|> globalScript ts

end JsProof.Test262.TryReceiver
