import Test262IntlSignLex

/-!
Source argument words and diagnostic strings share one operand order.
Method and assertion names must match the selected presentation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSign
open Values Objects


open Intl.Sign
open Intl.Options (ascii)
open PromiseMethod (take Reader)

namespace Read

def literal (s : String) := Runtime.Lexeme.str (ascii s)

def signed : Bool → Words → Words
  | true,t => .minus::t
  | false,t => t

def magnitude : Magnitude → Runtime.Lexeme
  | .zero => .number 0
  | .tiny => .word "#tiny"
  | .hundredth => .word "#hundredth"
  | .large => .number 987

def words : Operand → Words
  | .nan => [.word "NaN"]
  | .infinity b => signed b [.word "Infinity"]
  | .finite b n => signed b [magnitude n]

def amount : Magnitude → String
  | .zero => "0"
  | .tiny => "0.0001"
  | .hundredth => "0.01"
  | .large => "987"

def label : Operand → String
  | .nan => "NaN"
  | .infinity b => if b then "-Infinity" else "Infinity"
  | .finite b n => if b then "-" ++ amount n else amount n

def fields := ["negative","negativeNearZero","negativeZero","zero","positiveNearZero","positive"]

def index : List String → Nat → String
  | [],_ => "#missing"
  | x::_,0 => x
  | _::xs,n+1 => index xs n

def binding (f : Form) (i : Nat) : Words :=
  if f.style = .dollars then [.word (index fields i)]
  else [.word "expected",.lb,.number i,.rb]

def message (parts : Bool) (f : Form) (i : Nat) (a : Operand) : Words :=
  match f.style with
  | .tenths => []
  | .dollars => if parts then [.comma,literal (index fields i)] else []
  | .plain =>
    if f.table || parts then [.comma,template (label a ++ " (${signDisplay})")]
    else [.comma,literal (label a)]

def name (f : Form) := if f = .rounding then "fmt" else "nf"

def call (parts : Bool) (f : Form) (arg : Operand) : Words :=
  let action : Words := if parts then [.word "verifyFormatParts",.lp] else
    [.word "assert",.dot,.word "sameValue",.lp]
  action ++ [.word (name f),.dot,.word (if parts then "formatToParts" else "format"),.lp] ++
    words arg ++ [.rp,.comma]

def endCall (parts : Bool) (f : Form) (i : Nat) (arg : Operand) : Words :=
  message parts f i arg ++ [.rp,.semi]

def style : Style → Words
  | .plain => []
  | .tenths => [.word "maximumFractionDigits",.colon,.number 1,.comma]
  | .dollars => [.word "style",.colon,literal "currency",.comma,
      .word "currency",.colon,literal "USD",.comma,
      .word "currencySign",.colon,literal "accounting",.comma]

def create (f : Form) (ts : Tokens) : Option (Site × Tokens) := do
  let head ← take [.word "const",.word (name f),.eq,.word "new",.word "Intl",.dot,
    .word "NumberFormat",.lp] ts
  let (tag,t) ← text head
  let loc ← locale tag
  let mode : Words := if f.table then [] else
    [.colon,literal (if f = .rounding then "exceptZero" else "negative")]
  let rest ← take ([.comma,.lc] ++ style f.style ++ [.word "signDisplay"] ++ mode ++
    [.rc,.rp,.semi]) t
  return (loc,rest)

def loop (f : Form) : Words :=
  let bound : Words := if f.style = .dollars then
      fields.flatMap (fun x => [.comma,.word x])
    else [.comma,.word "...",.word "expected"]
  [.word "for",.lp,.word "const",.lb,.word "signDisplay"] ++ bound ++
    [.rb,.word "of",.word "tests",.rp,.lc]

end Read
end JsProof.Test262.IntlSign
