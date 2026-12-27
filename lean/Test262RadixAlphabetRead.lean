import Test262RadixAlphabet
import Test262RadixRead

/-! The counter names are lexical bindings. Distinct names, repeated
lookups and the absence of a line break before ++ are checked in the
source. The first limit is inclusive and the second is exclusive. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 18000

namespace JsProof.Test262.NumberRadix.Alphabet
open Values
open ProtoRealm.Read (take word)

abbrev Tokens := NumberRadix.Tokens
abbrev lexAll := NumberRadix.lexAll

def literal (ts : Tokens) : Option (Nat × Tokens) := do
  let (x,t) ← word ts
  let n ← Numeral.value true ((bytes x).map Char.toNat)
  let .natural k := Objects.ArraySearch.truncate n | none
  guard (k ≤ 255 ∧ n = .ofNat k)
  return (k,t)

def head (ts : Tokens) : Option (String × Nat × Tokens) := do
  let (i,t) ← word (← take [.word "for",.lp,.word "let"] ts)
  guard (Realm.scriptIdentifier i)
  let (n,t) ← literal (← take [.eq] t)
  return (i,n,← take [.semi,.word i] t)

def update (x : String) (ts : Tokens) : Option Tokens := do
  let ⟨.increment,false⟩ :: t ← take [.semi,.word x] ts | none
  take [.rp,.lc] t

def parse (ts : Tokens) : Option Program := do
  let (r,first,t) ← head ts
  let (last,t) ← literal (← take [.word "<="] t)
  let (i,start,t) ← head (← update r t)
  guard (i ≠ r)
  let t ← update i (← take [.word "<",.word r] t)
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word i,.dot,.word "toString",.lp,.word r,.rp,.comma,
    .word "String",.dot,.word "fromCharCode",.lp,.word i,.plus] t
  let (shift,t) ← literal t
  let [] ← take [.rp,.rp,.semi,.rc,.rc] t | none
  return ⟨first,last,start,shift⟩

def probe (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

def Pass (strict : Bool) (effective : String) :=
  ∃ header body ts p, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Lex.Scanned false (bytes body) ts ∧
    parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,ts,p,congrArg (script strict) bind,comment,lexed lex,parsed,verified.mp ok⟩

end JsProof.Test262.NumberRadix.Alphabet
