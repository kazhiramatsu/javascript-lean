import Test262PromiseLiftHeap

/-!
Typed source operands and mandatory statement endings. Method arguments, expected values and messages come from the input. The symbol reference is available only in profiles with its declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift.Read
open PromiseMethod (take message sameLine)
open JsProof.Test262.Runtime (Lexeme)
open Values (Text)

def word : Reader String
  | ⟨.word x,_⟩ :: ts => some (x,ts)
  | _ => none

def numeral : Reader Nat
  | ⟨.number n,_⟩ :: ts => some (n,ts)
  | _ => none

def string : Reader Text
  | ⟨.str s,_⟩ :: ts => some (s,ts)
  | _ => none

def flag : Reader Bool
  | ⟨.word "false",_⟩ :: t => some (false,t)
  | ⟨.word "true",_⟩ :: t => some (true,t)
  | _ => none

def method : Reader Method
  | ⟨.word "catch",_⟩ :: t => some (.recover,t)
  | ⟨.word "finally",_⟩ :: t => some (.cleanup,t)
  | ⟨.word "then",_⟩ :: t => some (.chain,t)
  | _ => none

def kind : Reader ErrorClass
  | ⟨.word "TypeError",_⟩ :: t => some (.typeError,t)
  | ⟨.word "Test262Error",_⟩ :: t => some (.testError,t)
  | _ => none

def lit (symbol : Bool) : Reader Val
  | ⟨.word "undefined",_⟩ :: t => some (undef,t)
  | ⟨.word "null",_⟩ :: t => some (.primitive .null,t)
  | ⟨.word "false",_⟩ :: t => some (bool false,t)
  | ⟨.word "true",_⟩ :: t => some (bool true,t)
  | ⟨.word "symbol",_⟩ :: t => if symbol then some (.symbol 1,t) else none
  | ⟨.number n,_⟩ :: t => some (number n,t)
  | ⟨.str s,_⟩ :: t => some (.primitive (.text s),t)
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t => some (.object emptyObject,t)
  | _ => none

def beginVar (name : String) := take [.word "var",.word name,.eq]
def setVar (name : String) (x : Lexeme) := take [.word "var",.word name,.eq,x,.semi]
def same := take [.word "assert",.dot,.word "sameValue",.lp]
def compare (name : String) (ts : Tokens) := do
  take [.word name,.comma] (← same ts)

def calls (name : String) : Reader Nat := fun ts => do
  let (n,t) ← numeral (← compare name ts)
  return (n,← message t)

def equal (name expected : String) (ts : Tokens) := do
  message (← take [.word expected] (← compare name ts))

def callback := take [.word "function",.lp,.rp,.lc]
def helperSymbol := take [.word "var",.word "symbol",.eq,.word "Symbol",.lp,.rp,.semi]

def pending (ts : Tokens) := do
  take [.rc,.rp] (← callback (← take [.word "new",.word "Promise",.lp] ts))

def pendingVar (name : String) (ts : Tokens) := do
  take [.semi] (← pending (← beginVar name ts))

def poison (ts : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] ts
  guard (sameLine t)
  let t ← take [.word "new",.word "Test262Error",.lp] t
  let t := ((string t).map Prod.snd).getD t
  take [.rp,.semi] t

def returning (ts : Tokens) : Option Tokens := do
  let t ← take [.word "return"] ts
  guard (sameLine t)
  return t

def throws : Reader ErrorClass := fun ts => do
  let (e,t) ← kind (← take [.word "assert",.dot,.word "throws",.lp] ts)
  return (e,← callback (← take [.comma] t))

def throwsEnd (ts : Tokens) :=
  do message (← take [.rp,.semi,.rc] ts)

def access : Reader Method := fun ts => do
  method (← take [.word "Promise",.dot,.word "prototype",.dot] ts)

def call : Reader Method := fun ts => do
  let (m,t) ← access ts
  return (m,← take [.dot,.word "call",.lp] t)

def annotation : Reader (List Check) := fun ts => do
  if let some t := (do take [.word "typeof"] (← same ts)) then
    let (.cleanup,t) ← access t | none
    let (expected,t) ← string (← take [.comma] t)
    return ([.typeName expected],← message t)
  return ([],ts)

def one (p : Trial) (ts : Tokens) : Option File :=
  if ts.isEmpty then some ⟨[p]⟩ else none

def series (item : Reader Trial) : Nat → Reader (List Trial)
  | 0,_ => none
  | n+1,ts => do
    if ts.isEmpty then return ([],[])
    let (p,t) ← item ts
    let (ps,rest) ← series item n t
    return (p :: ps,rest)

def group (item : Reader Trial) (ts : Tokens) : Option File := do
  let (p :: ps,[]) ← series item 13 ts | none
  return ⟨p :: ps⟩

end JsProof.Test262.PromiseLift.Read
