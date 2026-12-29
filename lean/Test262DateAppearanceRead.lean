import Test262DateAppearanceRun
import Test262ArrayLengthRestoreRead
import Test262FunctionAliasChunk

/-!
Each declaration is followed immediately by one observation of its
freshly bound object. No other local references occur and the binder
cannot shadow any intrinsic. A constructor argument reader parameter
keeps helper-enabled inputs separate from ordinary Scripts.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateAppearance
open Objects Objects.Dates
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take Reader)
open EnumerateOwnFlag (localName text endAssert)
open ArrayLengthRestore (natural same)

abbrev lexAll := FunctionAlias.lex
abbrev Inputs := Tokens → Option (Dates.Input × Tokens)

def parts : List Int → Option Parts
  | [y,m] => some {year := y,month := m}
  | [y,m,d] => some {year := y,month := m,day := d}
  | [y,m,d,h] => some {year := y,month := m,day := d,hour := h}
  | [y,m,d,h,t] => some {year := y,month := m,day := d,hour := h,minute := t}
  | [y,m,d,h,t,s] => some {year := y,month := m,day := d,hour := h,minute := t,second := s}
  | [y,m,d,h,t,s,n] => some ⟨y,m,d,h,t,s,n⟩
  | _ => none

def digits : Nat → Reader (List Int)
  | 0,_ => none
  | n+1,t => do
    let (a,t) ← natural t
    match t with
    | ⟨.rp,_⟩::u => return ([a],u)
    | ⟨.comma,_⟩::u =>
      let (rest,v) ← digits n u
      return (a::rest,v)
    | _ => none

def calendar : Inputs := fun t => do
  let (xs,t) ← digits 7 t
  return (.fields (← parts xs),t)

def instanceOf (input : Inputs) (ts : Tokens) : Option (Dates.Input × Tokens) := do
  input (← take [.word "new",.word "Date",.lp] ts)

def expected (tag : Values.Text → Probe) (ts : Tokens) : Option (Probe × Tokens) := do
  let (s,t) ← text (← take [.comma] ts)
  return (tag s,← endAssert t)

def prop := [Runtime.Lexeme.word "constructor",Runtime.Lexeme.dot,.word "prototype"]
def proto := [Runtime.Lexeme.word "Date",.dot,.word "prototype"]

def readSame (x : String) (ts : Tokens) : Option (Probe × Tokens) := do
  match ts with
  | ⟨.word "typeof",_⟩::t =>
    let t ← take [.word x] t
    if let some u := take (.dot::prop) t then expected .protoKind u
    else expected .kind t
  | ⟨.word "Date",_⟩::_ =>
    return (.identical,← endAssert (← take (proto ++ [.comma,.word x,.dot] ++ prop) ts))
  | ⟨.word "Object",_⟩::_ =>
    expected (.tag false) (← take [.word "Object",.dot,.word "prototype",.dot,.word "toString",
      .dot,.word "call",.lp,.word x,.rp] ts)
  | _ => expected (.tag true) (← take [.word x,.dot,.word "toString",.lp,.rp] ts)

def different := take [.word "assert",.dot,.word "notSameValue",.lp]

def bound (x : String) (ts : Tokens) : Option (Probe × Tokens) := do
  if let some u := same ts then readSame x u
  else if let some u := different ts then
    return (.defined,← endAssert (← take [.word x,.comma,.word "undefined"] u))
  else
    let t ← take [.word "assert",.lp] ts
    let (b,t) := match t with
      | ⟨.bang,_⟩::t => (false,t)
      | _ => (true,t)
    let t ← take (proto ++ [.dot,.word "isPrototypeOf",.lp,.word x,.rp]) t
    return (.parent b,← endAssert t)

def one (input : Inputs) (ts : Tokens) : Option (Row × Tokens) := do
  match ts with
  | ⟨.word "var",_⟩::t =>
    let (x,t) ← localName t
    guard (x != "Date" && x != "undefined")
    let (arg,t) ← instanceOf input (← take [.eq] t)
    let (probe,t) ← bound x (← take [.semi] t)
    return (⟨arg,probe⟩,t)
  | _ =>
    if let some t := same ts then
      let (arg,t) ← instanceOf input (← take [.word "typeof"] t)
      let (probe,t) ← expected .kind t
      return (⟨arg,probe⟩,t)
    else
      let (arg,t) ← instanceOf input (← different ts)
      return (⟨arg,.defined⟩,← endAssert (← take [.comma,.word "undefined"] t))

def rows (input : Inputs) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (r,t) ← one input t
    return r :: (← rows input n t)

def parseWith (input : Inputs) (ts : Tokens) : Option Program := do
  let assigned := take (proto ++ [.dot,.word "toString",.eq,.word "Object",.dot,
    .word "prototype",.dot,.word "toString",.semi]) ts
  let rs ← rows input 64 (assigned.getD ts)
  guard (!rs.isEmpty && rs.all fun r => match r.probe with
    | .tag borrowed _ => borrowed == assigned.isSome
    | _ => true)
  return ⟨assigned.isSome,rs⟩

def parse := parseWith calendar

end JsProof.Test262.DateAppearance
