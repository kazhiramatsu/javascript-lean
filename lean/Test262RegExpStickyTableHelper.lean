import Test262RegExpStickyTableRun

/-! Read a closed helper with pairwise distinct arguments and locals.
Every property name, loop bound, branch condition and variable use is
checked. Both postfix increments obey the restricted line rule. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpStickyTable
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World getter)
open RegExpCore (AnswerId)
open RegExpExec (lastKey)
open RegExpExecArguments (read Saw saw)
open RegExpMatchReject (put written)
open RegExpSteps (ops)
open RegExpModifier (Source createRx Entered entered)
open RegExpContext (Literal invoke Invoked invoked)
open Objects.RegExpContext (CursorWrite cursor_write)
open RegExpLiveCursor (safe)

structure Header where
  fn : String
  rx : String
  subject : String
  table : String
  index : String
  result : String
  answer : String

def fresh (bound : List String) (name : String) :=
  safe (["globalThis","Math","Array","NaN","Infinity"] ++ bound) name

def Header.names (x : Header) := [x.fn,x.rx,x.subject,x.table,x.index,x.result,x.answer]

def distinct (bound : List String) : List String → Bool
  | [] => true
  | n::ns => fresh bound n && distinct (n::bound) ns

def signature : Reader (String × String × String × String)
  | .word "function" :: .word f :: .lp :: .word r :: .comma :: .word s :: .comma ::
    .word xs :: .rp :: .lc :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word table :: .dot :: .word "length" :: .comma :: .word subject :: .dot ::
    .word "length" :: .sign false :: .decimal 1 :: .rp :: .semi :: ts => do
    guard (table = xs ∧ subject = s)
    return ((f,r,s,xs),ts)
  | _ => none

def entryLoop (table : String) : Reader (String × String)
  | .word "for" :: .lp :: .word "var" :: .word i :: .gt :: .decimal 0 :: .semi ::
    .word n :: .word "<" :: .word array :: .dot :: .word "length" :: .semi ::
    .word inc :: .question :: .rp :: .lc :: .word "var" :: .word x :: .gt ::
    .word items :: .lb :: .word k :: .rb :: .semi :: ts => do
    guard (n = i ∧ inc = i ∧ k = i ∧ array = table ∧ items = table)
    return ((i,x),ts)
  | _ => none

def invocation (rx subject index : String) : Reader String
  | .word r :: .dot :: .word "lastIndex" :: .gt :: .word k :: .semi ::
    .word "var" :: .word ans :: .gt :: .word self :: .dot :: .word "exec" ::
    .lp :: .word s :: .rp :: .semi :: ts => do
    guard (r = rx ∧ k = index ∧ self = rx ∧ s = subject)
    return (ans,ts)
  | _ => none

def missing (h : Header) : Tokens → Option Tokens
  | .word "if" :: .lp :: .word x :: .equal true false :: .word "null" :: .rp :: .lc ::
    .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word rx :: .dot ::
    .word "lastIndex" :: .comma :: .decimal 0 :: .rp :: .semi ::
    .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word ans :: .comma ::
    .word "null" :: .rp :: .semi :: .rc :: .word "else" :: .lc :: ts => do
    guard (x = h.result ∧ rx = h.rx ∧ ans = h.answer)
    return ts
  | _ => none

def found (h : Header) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word rx :: .dot ::
    .word "lastIndex" :: .comma :: .word x :: .dot :: .word "lastIndex" :: .rp :: .semi ::
    .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word a :: .word "!==" ::
    .word "null" :: .comma :: .word "true" :: .rp :: .semi :: ts => do
    guard (rx = h.rx ∧ x = h.result ∧ a = h.answer)
    return ts
  | _ => none

def size (h : Header) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word a :: .dot ::
    .word "length" :: .comma :: .word x :: .dot :: .word "matches" ::
    .dot :: .word "length" :: .rp :: .semi :: ts => do
    guard (a = h.answer ∧ x = h.result)
    return ts
  | _ => none

def slots (h : Header) : Tokens → Option Tokens
  | .word "for" :: .lp :: .word "var" :: .word j :: .gt :: .decimal 0 :: .semi ::
    .word i :: .word "<" :: .word result :: .dot :: .word "matches" :: .dot ::
    .word "length" :: .semi :: .word inc :: .question :: .rp :: .word "assert" ::
    .dot :: .word "sameValue" :: .lp :: .word a :: .lb :: .word k :: .rb :: .comma ::
    .word x :: .dot :: .word "matches" :: .lb :: .word atIndex :: .rb :: .rp :: .semi :: ts => do
    guard (fresh h.names j)
    guard (i = j ∧ result = h.result ∧ inc = j ∧ a = h.answer ∧
      k = j ∧ x = h.result ∧ atIndex = j)
    return ts
  | _ => none

def ending (h : Header) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word a :: .dot ::
    .word "index" :: .comma :: .word x :: .dot :: .word "index" :: .rp :: .semi ::
    .rc :: .rc :: .rc :: ts => do
    guard (a = h.answer ∧ x = h.result)
    return ts
  | _ => none

def helper (ts : Tokens) : Option (String × Tokens) := do
  let ((f,rx,s,xs),ts) ← signature ts
  let ((i,x),ts) ← entryLoop xs ts
  let (a,ts) ← invocation rx s i ts
  let h : Header := ⟨f,rx,s,xs,i,x,a⟩
  guard (distinct [] h.names)
  let ts ← missing h ts
  let ts ← found h ts
  let ts ← size h ts
  let ts ← slots h ts
  return (f,← ending h ts)

end JsProof.Test262.RegExpStickyTable
