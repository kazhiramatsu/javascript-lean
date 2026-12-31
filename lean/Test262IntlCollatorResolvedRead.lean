import Test262IntlPluralPropertiesRead
import Test262IntlLocaleCut
import Test262IntlNumeralLex

/-!
The array spread must have three adjacent dots. Read explicit
comparison values and the mandatory probes from the source, followed
by exactly the two guarded blocks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorResolved
open Values Objects


open PromiseMethod (take Reader)
open IntlNumeral.Read (text)
open IntlPluralProperties (descriptor q)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def next : IntlLocaleCut.Step := fun line c cs =>
  match c,cs with
  | '.', '.'::'.'::t => some (.symbol (.word "..."),t)
  | _,_ => PromiseMethod.extra line c cs
def lexAll := IntlLocaleCut.lexAll next

structure Program where
  usage : Text
  sensitivity : Text
  punctuation : Bool
  properties : List Text
  deriving Repr, Lean.ToExpr

def make (k : String) : Words :=
  [.word "var",.word k,.eq,.word "new",.word "Intl",.dot,.word "Collator",
   .lp,.rp,.dot,.word "resolvedOptions",.lp,.rp,.semi]

def different : Words := [.word "assert",.dot,.word "notSameValue",.lp]
def lookup (k : String) : Words := [.word "actual",.dot,.word k]
def introWords : Words :=
  make "actual" ++ make "actual2" ++ different ++
  [.word "actual2",.comma,.word "actual",.comma,q "resolvedOptions returned the same object twice.",
   .rp,.semi,.word "var",.word "collations",.eq,.lb,q "default",.comma,
   .word "...",.word "allCollations",.lp,.rp,.rb,.semi,
   .word "assert",.lp,.word "isCanonicalizedStructurallyValidLanguageTag",.lp] ++
  lookup "locale" ++ [.rp,.comma,q "Invalid locale: ",.plus] ++ lookup "locale" ++ [.rp,.semi]

def same (k : String) : Words :=
  [.word "assert",.dot,.word "sameValue",.lp] ++ lookup k ++ [.comma]

def notCollation (tag : String) :=
  different ++ lookup "collation" ++ [.comma,q tag,.rp,.semi]

def find (k : String) : Words :=
  [.dot,.word "indexOf",.lp] ++ lookup k ++ [.rp,.comma,.minus,.number 1]

def known : Words :=
  notCollation "search" ++ notCollation "standard" ++ different ++ [.word "collations"] ++
  find "collation" ++ [.comma,q "Invalid collation: ",.plus] ++ lookup "collation" ++ [.rp,.semi]

def probe : Words := [.word "verifyProperty",.lp,.word "actual",.comma]
def finish : Words := [.comma,.word "dataPropertyDesc",.rp,.semi]

def names : Nat → Reader (List Text)
  | 0,ts => some ([],ts)
  | n+1,ts => do
    let (k,t) ← text (← take probe ts)
    let (ks,t) ← names n (← take finish t)
    return (k::ks,t)

def guarded (k : String) (choices : Words) : Words :=
  [.word "if",.lp,.word "actual",.dot,.word "hasOwnProperty",.lp,q k,.rp,.rp,.lc] ++
  different ++ [.lb] ++ choices ++ [.rb] ++ find k ++ [.rp,.semi] ++
  probe ++ [q k] ++ finish ++ [.rc]

def flag : Reader Bool
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (u,t) ← text (← take (introWords ++ same "usage") ts)
  let (s,t) ← text (← take ([.rp,.semi] ++ same "sensitivity") t)
  let (b,t) ← flag (← take ([.rp,.semi] ++ same "ignorePunctuation") t)
  let (ks,t) ← names 5 (← take ([.rp,.semi] ++ known ++ descriptor) t)
  let t ← take (guarded "numeric" [.word "true",.comma,.word "false"]) t
  let [] ← take (guarded "caseFirst" [q "upper",.comma,q "lower",.comma,q "false"]) t | none
  return ⟨u,s,b,ks⟩

end JsProof.Test262.IntlCollatorResolved
