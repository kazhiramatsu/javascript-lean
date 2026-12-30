import Test262AwaitOrderData
import Test262BindingLex
import Test262AsyncFromSyncSyntax

/-!
Complete async Script grammar. The lexical join between a postfix target and ++ and between async and function is checked even through comments. Only pure message literals may be omitted from the comparison projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AwaitOrder
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open Destructuring (Reader)
open AsyncFromSync (take textToken tight finish)
open FunctionNew (Store deny)

abbrev lex := Destructuring.lexAll

theorem scanned (ok : lex b = .ok ts) : Destructuring.Scanned false (bytes b) ts := by
  unfold lex Destructuring.lexAll at ok
  dsimp only at ok
  cases step : Destructuring.scan ((bytes b).length+1) false (bytes b) with
  | none => rw [step] at ok;cases ok
  | some out => rw [step] at ok;cases ok;exact Destructuring.scan_sound step


def number : Reader Nat
  | ⟨.number n,_⟩::ts => do guard (n ≤ 999999); pure (n,ts)
  | _ => none

def item (ts : Tokens) : Option (Item × Tokens) := do
  let (s,t) ← textToken ts
  if let some tail := take [.plus,.word "value"] t then
    return (.plusValue s,tail)
  pure (.literal s,t)

def items : Nat → Reader (List Item)
  | 0,_ => none
  | n+1,ts => do
    if let some t := take [.rb] ts then return ([],t)
    let (x,t) ← item ts
    if let some tail := take [.rb] t then return ([x],tail)
    let (xs,t) ← items n (← take [.comma] t)
    pure (x::xs,t)

def callPush := take [.word "actual",.dot,.word "push",.lp]
def endCall := take [.rp,.semi]

def awaitPush (ts : Tokens) : Option (Values.Text × Tokens) := do
  let (s,t) ← textToken (← callPush ts)
  pure (s,← take [.plus,.word "await",.word "patched",.rp,.semi] t)

def later : Nat → Reader (List Values.Text)
  | 0,_ => none
  | n+1,t => do
    if let some tail := take [.rc] t then return ([],tail)
    let (s,t) ← awaitPush t
    let (tail,t) ← later n t
    pure (s::tail,t)

def trigger (t : Tokens) : Option Tokens := do
  take [.word "function",.word "trigger",.lp,.rp,.lc] (← AsyncFromSync.start "async" t)

def beforeTrigger (t : Tokens) := take [.word "patched",.dot,.word "then",.eq,.word "function",.lp] t
def bump (t : Tokens) : Option Tokens := do
  take [.increment,.semi] (← tight (← take [.word "thenCallCount"] t))

def native (n : Nat) (t : Tokens) : Option (Mode × Tokens) := do
  let t ← take [.word "const",.word "patched",.eq,.word "Promise",.dot,.word "resolve",.lp,
    .word "value",.rp,.semi] t
  let t ← bump (← take [.word "...",.word "args",.rp,.lc] (← beforeTrigger t))
  let t ← take [.word "Promise",.dot,.word "prototype",.dot,.word "then",.dot,.word "apply",.lp,
    .word "this",.comma,.word "args",.rp,.semi,.rc,.semi] t
  let (s,t) ← awaitPush (← trigger t)
  pure (.patched n s,← take [.rc] t)

def custom (t : Tokens) : Option (Mode × Tokens) := do
  let t ← beforeTrigger (← take [.word "const",.word "patched",.eq,.lc,.rc,.semi] t)
  let t ← bump (← take [.word "fulfill",.comma,.word "reject",.rp,.lc] t)
  let t ← take [.word "fulfill",.lp,.word "thenCallCount",.rp,.semi,.rc,.semi] t
  let (s,t) ← awaitPush (← trigger t)
  let (rest,t) ← later 8 t
  pure (.counter s rest,t)

def direct (n : Nat) (t : Tokens) : Option (Mode × Tokens) := do
  let t ← take [.word "function",.word "pushAwaitSync",.lp,.word "value",.rp,.lc] t
  let (s,t) ← textToken (← callPush t)
  let t ← trigger (← take [.plus,.word "value",.rp,.semi,.rc] t)
  pure (.synchronous n s,← take [.word "await",.word "pushAwaitSync",.lp,.word "value",.rp,.semi,.rc] t)

def choose (counter : Bool) (value : Option Nat) (ts : Tokens) :=
  match counter,value with
  | true,some n => native n ts
  | true,none => custom ts
  | false,some n => direct n ts
  | false,none => none

def check (counter : Bool) (t : Tokens) : Option (Option Nat × Tokens) := do
  let t ← take [.word "function",.word "checkAssertions",.lp,.rp,.lc,.word "assert",.dot,
    .word "compareArray",.lp,.word "actual",.comma,.word "expected",.comma] t
  let (_,t) ← textToken t
  let t ← endCall t
  if counter then
    let (n,t) ← number (← take [.word "assert",.dot,.word "sameValue",.lp,.word "thenCallCount",.comma] t)
    let (_,t) ← textToken (← take [.comma] t)
    let t ← finish (← take [.rp] t)
    return (some n,← take [.rc] t)
  pure (none,← take [.rc] t)

def chain := take [.word "trigger",.lp,.rp,.dot,.word "then",.lp,.word "checkAssertions",.rp,
  .dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi]

def pushText (t : Tokens) : Option (Values.Text × Tokens) := do
  let (s,t) ← textToken (← callPush t)
  pure (s,← endCall t)

def branches : Nat → Tokens → Option (List Values.Text)
  | 0,_ => none
  | _,[⟨.semi,_⟩] => some []
  | n+1,t => do
    let t ← take [.dot,.word "then",.lp,.word "function",.lp,.rp,.lc] t
    let (s,t) ← pushText t
    let tail ← branches n (← take [.rc,.rp] t)
    pure (s::tail)

def side (t : Tokens) : Option (Values.Text × List Values.Text) := do
  let t ← take [.word "new",.word "Promise",.lp,.word "function",.lp,.word "resolve",.rp,.lc] t
  let (s,t) ← pushText t
  let t ← take [.word "resolve",.lp,.rp,.semi,.rc,.rp] t
  pure (s,← branches 16 t)

def constant (t : Tokens) : Option (Option Nat × Tokens) := do
  if let some t := take [.word "const",.word "value",.eq] t then
    let (n,t) ← number t
    return (some n,← take [.semi] t)
  pure (none,t)

def parse (t : Tokens) : Option Program := do
  let count := take [.word "let",.word "thenCallCount",.eq,.number 0,.semi] t
  let (value,t) ← constant (count.getD t)
  let t ← take [.word "const",.word "actual",.eq,.lb,.rb,.semi,
    .word "const",.word "expected",.eq,.lb] t
  let (wanted,t) ← items 24 t
  let (mode,t) ← choose count.isSome value (← take [.semi] t)
  let (n,t) ← check count.isSome t
  let (s,others) ← side (← chain t)
  pure ⟨mode,wanted,n,s,others⟩

end JsProof.Test262.AwaitOrder
