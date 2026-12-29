import Test262NumericWrappersRun

/-!
The reader accepts fresh primitive wrappers of the matching family
in a first argument or radix position. An else clause contains a checked
second call and division by its result. Lowering a pair to consecutive
tests is sound for successful paths since a true condition always enters
a syntactically complete throwing branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericWrappers
open JsProof.Values JsProof.Objects
open NumericPrefix (V Op Policy Expected)
open BoxedBrand (Family World)

abbrev Tokens := NumericPrefix.Tokens
namespace Read
open NumericPrefix.Read (Parser numeric argument invoke finish expected)
open JsProof.Test262.Runtime (Input)

def division : NumericPrefix.Item := .raw (.word "/")

-- '/' here denotes a division punctuator, never a possible identifier.
-- Both comment forms go through Runtime.Lex.read and strings are consumed
-- atomically before any punctuation or whitespace handling.
def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,_,'!'::'='::'='::tail => do return .different :: (← scan n false tail)
  | n+1,thrown,c::cs => do
    if c = '/' ∧ cs.head? ≠ some '/' ∧ cs.head? ≠ some '*' then
      return division :: (← scan n false cs)
    if NumericPrefix.Read.numericStart c cs then
      let (v,t) ← NumericPrefix.Read.number c cs
      return .numeral v :: (← scan n false t)
    let (step,t) ← Runtime.Lex.read false false c cs
    match step with
    | .symbol l => do return .raw l :: (← scan n (l == .word "throw") t)
    | .space line => do
      guard (!(thrown && line))
      scan n thrown t

def family : String → Option Family
  | "Number" => some .number
  | "String" => some .string
  | "Boolean" => some .boolean
  | _ => none

def box : Parser Argument
  | .raw (.word "new")::.raw (.word name)::.raw .lp::ts => do
    let f ← family name
    let (d,.raw .rp::t) ← argument ts | none
    guard (f.accepts d)
    return (.box f d,t)
  | _ => none

def input (ts : Tokens) : Option (Argument × Tokens) := do
  if let some boxed := box ts then return boxed
  let (d,t) ← argument ts
  return (.raw d,t)

def allowedNumber (k : NumericPrefix.Op) (n : Number) :=
  n.isNaN || n.isZero || !n.isFinite || decide (n = .ofInt (-1)) || decide (n = .ofNat 1) ||
    (decide (k = .floating) && decide (Decimal.ofRatio true 11 10 = some n))

def allowed (k : NumericPrefix.Op) : Argument → Bool
  | .raw (.number n) | .box .number (.number n) => allowedNumber k n
  | .box .. => true
  | _ => false

def call (k : NumericPrefix.Op) : Parser Call
  | .raw (.word label)::.raw .lp::ts => do
    guard (label = k.name)
    let (a,t) ← input ts
    match t with
    | .raw .rp::tail =>
      guard (allowed k a)
      return (⟨k,a,none⟩,tail)
    | .raw .comma::more =>
      guard (k = .integer)
      let .raw (.text _) := a | none
      let (r,.raw .rp::tail) ← box more | none
      return (⟨k,a,some r⟩,tail)
    | _ => none
  | _ => none

def subject (k : NumericPrefix.Op) : Parser (Flavor × Call)
  | .raw (.word "String")::.raw .lp::ts => do
    let (c,.raw .rp::t) ← call k ts | none
    return ((.string,c),t)
  | ts => do
    let (c,t) ← call k ts
    return ((.number,c),t)

def right (k : NumericPrefix.Op) (fl : Flavor) (ts : Tokens) : Option (Right × Tokens) := do
  if fl = .string then
    let .raw (.str s)::t := ts | none
    guard (s = [78,97,78])
    return (.literal (.text s),t)
  let (e,t) ← expected k ts
  match e with
  | .number n => return (.literal (.number n),t)
  | .call c => return (.call ⟨c.op,.raw c.value,c.radix.map Argument.raw⟩,t)

def failure (fl : Flavor) (first : Call) : Tokens → Option Tokens
  | .raw .rp::.raw .lc::.raw (.word "throw")::.raw (.word "new")::
    .raw (.word "Test262Error")::.raw .lp::.raw (.str _)::.raw .plus::.raw .lp::ts => do
    let ((form,dup),.raw .rp::.raw .rp::.raw .semi::.raw .rc::t) ← subject .floating ts | none
    guard (form = fl ∧ dup = first)
    return t
  | _ => none

def alternate (first : Call) : Parser Row
  | .raw (.word "else")::.raw .lc::.raw (.word "if")::.raw .lp::.numeral n::
    .raw (.word "/")::ts => do
    guard (n = .ofNat 1)
    let (dup,.different::t) ← call .floating ts | none
    guard (dup = first)
    let (r,u) ← right .floating .number t
    let .raw .rc::tail ← failure .number first u | none
    return (⟨true,.reciprocal,dup,r⟩,tail)
  | _ => none

def branch : Parser (List Row)
  | .raw (.word "if")::.raw .lp::ts => do
    let ((fl,c),.different::t) ← subject .floating ts | none
    let (rhs,t) ← right .floating fl t
    let tail ← failure fl c t
    let row : Row := ⟨true,fl,c,rhs⟩
    if let .raw (.word "else")::_ := tail then
      guard (fl = .number)
      let (other,rest) ← alternate c tail
      return ([row,other],rest)
    return ([row],tail)
  | _ => none

def same (k : NumericPrefix.Op) : Parser Row
  | .raw (.word "assert")::.raw .dot::.raw (.word "sameValue")::.raw .lp::ts => do
    let ((fl,c),.raw .comma::t) ← subject k ts | none
    let (r,t) ← right k fl t
    return (⟨false,fl,c,r⟩,← finish t)
  | _ => none

def rows : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    if let .raw (.word "if")::_ := ts then
      let (head,t) ← branch ts
      return head ++ (← rows n t)
    let (q,t) ← same .integer ts <|> same .floating ts
    return q :: (← rows n t)

end Read

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match Read.scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "numeric-wrappers" "unsupported token"

def parse (ts : Tokens) : Option Program := do
  let _::_ := ts | none
  return ⟨← Read.rows ts.length ts⟩

end JsProof.Test262.NumericWrappers
