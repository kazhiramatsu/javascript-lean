import Test262RegExpStrictResetRun
import Test262RegExpUnicodeScan
import Test262GlobalNames

/-! Fresh var names each denote a single binding. Read only an
ASCII letter with exactly the global flag, a non-writable descriptor,
and a call on the original subject inside an assertion thunk. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpStrictReset
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open RegExpTemplate (Frame text library)
open Objects.RegExpReset (Readable Barrier)
open RegExpExec (lastKey)
open RegExpRecompile (number)
abbrev lexAll := RegExpUnicodeScan.lexAll

def safe (bound : List String) (name : String) :=
  Realm.scriptIdentifier name && !bound.contains name &&
    !["assert","arguments","eval","undefined","Object","TypeError","RegExp","String"].contains name

def literal (name : String) : Option Nat := do
  let ['/',c,'/','g'] := bytes name | none
  guard ('a' ≤ c ∧ c ≤ 'z' ∨ 'A' ≤ c ∧ c ≤ 'Z')
  return c.toNat

def binding (bound : List String) : Reader (String × Nat)
  | .word "var" :: .word name :: .gt :: .word rx :: .semi :: ts => do
    guard (safe bound name)
    return ((name,← literal rx),ts)
  | _ => none

def value : Reader (Option Nat)
  | .rc :: .rp :: .semi :: ts => some (none,ts)
  | .comma :: .word "value" :: .colon :: .decimal v :: .rc :: .rp :: .semi :: ts => do
    guard (v ≤ 9007199254740991)
    return (some v,ts)
  | _ => none

def descriptor (name : String) : Reader (Option Nat)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word id :: .comma ::
    .text last :: .comma :: .lc :: .word "writable" :: .colon :: .word "false" :: ts => do
    guard (id = name ∧ Key.string last = lastKey)
    value ts
  | _ => none

def post (name : String) : Reader Nat
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word id :: .dot ::
    .word "lastIndex" :: .comma :: .decimal n :: .rp :: .semi :: ts => do
    guard (id = name ∧ n ≤ 9007199254740991)
    return (n,ts)
  | _ => none

def call (name : String) : Reader (Method × Option Nat)
  | .word "match" :: .lp :: .word id :: .rp :: .semi :: .rc :: .rp :: .semi :: ts => do
    guard (id = name)
    return ((.matching,none),ts)
  | .word "replace" :: .lp :: .word id :: .comma :: .text repl :: .rp :: .semi ::
    .rc :: .rp :: .semi :: ts => do
    guard (id = name)
    let (n,tail) ← post name ts
    return ((.replace repl,some n),tail)
  | _ => none

def thrown (subject name : String) : Reader (Method × Option Nat)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: .word id :: .dot :: ts => do
    guard (subject = id)
    call name ts
  | _ => none

def rows (subject : String) : Nat → List String → Tokens → Option (List Row)
  | _,_,[] => some []
  | n+1,bound,ts => do
    let ((name,c),tail) ← binding bound ts
    let (v,rest) ← descriptor name tail
    let ((m,expected),xs) ← thrown subject name rest
    return ⟨c,v,m,expected⟩ :: (← rows subject n (name :: bound) xs)
  | _,_,_ => none

def beginScript : Reader (String × Text)
  | .word "var" :: .word s :: .gt :: .text input :: .semi :: ts => do
    guard (safe [] s && !ts.isEmpty)
    return ((s,input),ts)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let ((s,input),xs) ← beginScript (ts.map Lex.Token.kind)
  return ⟨input,← rows s xs.length [s] xs⟩

end JsProof.Test262.RegExpStrictReset
