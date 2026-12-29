import Test262DateHintRun
import Test262DateAppearanceRead

/-!
Distinct counters initialized to zero, then one object literal and
one generic Date method call. All method effects and all counter
observations must use those declared bindings. Return is restricted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateHint
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word Reader)
open EnumerateOwnFlag (localName text endAssert)
open ArrayLengthRestore (natural same)

abbrev lexAll := DateAppearance.lexAll

def semis : Tokens → Tokens
  | ⟨.semi,_⟩::t => semis t
  | t => t

def counters : Nat → List String → Tokens → Option (List String × String × Tokens)
  | 0,_,_ => none
  | n+1,used,t => do
    let (x,t) ← localName (← take [.word "var"] t)
    guard (!used.contains x && !["Date","Symbol","TypeError","RangeError"].contains x)
    let t ← take [.eq] t
    if let some t := take [.number 0,.semi] t then counters n (x::used) (semis t)
    else return (used,x,← take [.lc] t)

def increment (names : List String) : Reader String := fun t => do
  let (x,t) ← word t
  guard (names.contains x)
  return (x,← take [.addEq,.number 1,.semi] t)

def answer : Reader (Option Values.Text)
  | ⟨.str s,false⟩::t => some (some s,t)
  | ⟨.lc,false⟩::⟨.rc,_⟩::t => some (none,t)
  | _ => none

def cell (x : String) (names : List String) : Reader Cell := fun ts => do
  if let some t := take [.word "get",.word x,.lp,.rp,.lc] ts then
    let (name,t) ← increment names t
    return (.getter name,← take [.rc] t)
  let t ← take [.word x,.colon] ts
  if let some t := take [.word "null"] t then return (.absentMethod,t)
  let (name,t) ← increment names (← take [.word "function",.lp,.rp,.lc] t)
  let (result,t) ← answer (← take [.word "return"] t)
  return (.method name result,← take [.semi,.rc] t)

def fields (names : List String) : Reader Literal := fun ts => do
  let (v,t) ← cell "valueOf" names ts
  let (s,t) ← cell "toString" names (← take [.comma] t)
  let t := (take [.comma] t).getD t
  return (⟨v,s⟩,← take [.rc,.semi] t)

def inherited (ts : Tokens) :=
  take [.word "Date",.dot,.word "prototype",.lb,.word "Symbol",.dot,
    .word "toPrimitive",.rb] ts

def call (x : String) : Reader Values.Text := fun ts => do
  let (hint,t) ← text (← take [.dot,.word "call",.lp,.word x,.comma] (← inherited ts))
  return (hint,← take [.rp] t)

def result (x : String) (ts : Tokens) : Option (Values.Text × Expect × Tokens) := do
  if let some t := same ts then
    let (hint,t) ← call x t
    let (expected,t) ← text (← take [.comma] t)
    return (hint,.text expected,← endAssert t)
  let (err,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] ts)
  guard (err == "TypeError" || err == "RangeError")
  let (hint,t) ← call x (← take [.comma,.word "function",.lp,.rp,.lc] t)
  return (hint,.error (err == "TypeError"),← endAssert (← take [.semi,.rc] t))

def claims (names : List String) : Nat → Tokens → Option (List (String × Nat))
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (name,t) ← word (← same ts)
    guard (names.contains name)
    let (k,t) ← natural (← take [.comma] t)
    return (name,k)::(← claims names n (← endAssert t))

def parse (ts : Tokens) : Option Program := do
  let (names,x,t) ← counters 5 [] ts
  let (obj,t) ← fields names t
  let (hint,expected,t) ← result x t
  return ⟨obj,hint,expected,← claims names t.length t⟩

end JsProof.Test262.DateHint
