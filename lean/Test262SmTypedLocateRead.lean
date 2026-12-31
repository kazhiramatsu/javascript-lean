import Test262SmTypedLocateRun
import Test262SmTypedIncludesSyntax

/-!
The exact control-flow shape of both search loops. A missing argument and an explicit undefined are distinct and so are unrounded and rounded needles.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedLocate
open Values (Number Datum Text)
open JsProof.Test262.Runtime (Tokens)
open SmTypedMethods (Reader items)
open AsyncFromSync (take numberToken)

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '.',d::e::tail =>
    if '0' ≤ d && d ≤ '9' && (e == ',' || e == ']' || e == ')') then
      some (.symbol (.tenths 0 (d.toNat-48)),e::tail)
    else SmTypedMethods.piece line c cs
  | _,_ => SmTypedMethods.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

def number : Reader Number
  | ⟨.tenths 0 d,_⟩::t => do
    guard (d ≤ 9)
    let n ← Decimal.ofParts false d (-1)
    pure (n,t)
  | ⟨.word "NaN",_⟩::t => some (.nan,t)
  | ⟨.minus,_⟩::⟨.number n,_⟩::t => do
    guard (n ≤ 4096)
    pure (if n = 0 then .negZero else .ofInt (-Int.ofNat n),t)
  | ⟨.number n,_⟩::t => do
    guard (n ≤ 4096)
    pure (.ofNat n,t)
  | _ => none

def datum (ts : Tokens) : Option (Datum × Tokens) := do
  let (n,t) ← number ts
  pure (.number n,t)

def term (ts : Tokens) : Option (Term × Tokens) := do
  if let some t := take [.word "Math",.dot] ts then
    let ⟨.word f,_⟩::t := t | none
    guard (f = "fround" ∨ f = "f16round")
    let (n,t) ← number (← take [.lp] t)
    return (if f = "fround" then .single n else .half n,← take [.rp] t)
  let (n,t) ← number ts
  pure (.literal n,t)

def beginCall := take [.word "assert",.dot,.word "sameValue",.lp]
def endCall := take [.rp,.semi]

def column (ts : Tokens) : Option (ByteConversions.Column × Tokens) := do
  let (xs,t) ← items datum (← take [.word "new",.word "constructor",.lp] ts)
  pure (xs,← take [.rp] t)

def offset (ts : Tokens) : Option (Option Datum × Tokens) := do
  if let some t := take [.comma] ts then
    if let some t := take [.word "undefined"] t then return (some .undef,t)
    let (n,t) ← datum t
    return (some n,t)
  pure (none,ts)

def invoke (last : Bool) (xs : ByteConversions.Column) (ts : Tokens) :
    Option (Query × Tokens) := do
  let (arg,t) ← term (← take [.dot,.word (entry last).key,.lp] ts)
  let (start,t) ← offset t
  let (answer,t) ← number (← take [.rp,.comma] t)
  pure (⟨xs,arg,start,answer⟩,← endCall t)

def query (last : Bool) (r : Route) (ts : Tokens) : Option (Item × Tokens) := do
  let (xs,t) ← column (← beginCall ts)
  let (q,t) ← invoke last xs t
  match r,q.offset with
  | .explicit,some .undef | .omitted,none => pure ()
  | .explicit,_ | .omitted,_ => none
  | _,_ => pure ()
  pure (⟨r,q⟩,t)

def group (last : Bool) (r : Route) : Nat → Reader (List Item)
  | 0,t => some ([],t)
  | k+1,t => do
    let (test,t) ← query last r t
    let (xs,t) ← group last r k t
    pure (test::xs,t)

def width := take [.word "constructor",.dot,.word "BYTES_PER_ELEMENT"]
def branch (n : Nat) (ts : Tokens) : Option Tokens := do
  take [.same,.number n,.rp,.lc] (← width (← take [.word "if",.lp] ts))

structure Head where
  length : Nat
  basic : List Item
  deriving Lean.ToExpr

def basic (last : Bool) (ts : Tokens) : Option (Head × Tokens) := do
  let t ← take [.word "for",.lp,.word "var",.word "constructor",.word "of",
    .word "anyTypedArrayConstructors",.rp,.lc] ts
  let (n,t) ← numberToken (← take [.word "constructor",.dot,.word "prototype",.dot,
    .word (entry last).key,.dot,.word "length",.comma] (← beginCall t))
  let (xs,t) ← group last .direct 5 (← endCall t)
  pure (⟨n,xs⟩,t)

def split (last : Bool) (ts : Tokens) : Option (List Item × Tokens) := do
  let t ← take [.word "if",.lp,.word "isFloatConstructor",.lp,.word "constructor",.rp,.rp,.lc] ts
  let (fs,t) ← group last .number 3 t
  let (ns,t) ← group last .integer 3 (← take [.rc,.word "else",.lc] t)
  pure (fs ++ ns,← take [.rc] t)

def extra (last : Bool) (ts : Tokens) : Option (List Item × Tokens) := do
  if !last then return ([],ts)
  let (omitted,t) ← query last .omitted ts
  let (explicit,t) ← query last .explicit t
  pure ([omitted,explicit],t)

structure End where
  text : Text
  tests : List Item
  deriving Lean.ToExpr

def hostile (last : Bool) (ts : Tokens) : Option (End × Tokens) := do
  let t ← SmTypedMethods.rejectedCalls (entry last) (entry last).key ts
  let (xs,t) ← column (← take [.word "Object",.dot,.word "defineProperty",.lp] (← beginCall t))
  let (msg,t) ← SmTypedMethods.raising t
  let (q,t) ← invoke last xs t
  let (later,t) ← extra last t
  pure (⟨msg,⟨.guarded,q⟩::later⟩,← take [.rc] t)

structure Narrow where
  cases : List Item
  wide : Nat
  deriving Lean.ToExpr

def narrow (last : Bool) (ts : Tokens) : Option (Narrow × Tokens) := do
  let t ← take [.word "for",.lp,.word "let",.word "constructor",.word "of",
    .word "anyTypedArrayConstructors",.dot,.word "filter",.lp,.word "isFloatConstructor",
    .rp,.rp,.lc] ts
  let (h,t) ← group last .half 2 (← branch 2 t)
  let (s,t) ← group last .single 2 (← branch 4 (← take [.rc,.word "else"] t))
  let t ← width (← beginCall (← take [.rc,.word "else",.lc] t))
  let (n,t) ← numberToken (← take [.comma] t)
  let (d,t) ← query last .double (← endCall t)
  pure (⟨h ++ s ++ [d],n⟩,← take [.rc,.rc] t)

end JsProof.Test262.SmTypedLocate
