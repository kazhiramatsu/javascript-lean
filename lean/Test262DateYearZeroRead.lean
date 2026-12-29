import Test262DateYearZeroRun
import Test262DateCoercionRead

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateYearZero
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take Reader)
open ArrayLengthRestore (same)
open EnumerateOwnFlag (localName text endAssert)

abbrev lexAll := DateCoercion.lexAll

def inputs : Nat → Reader (List Values.Text)
  | 0,_ => none
  | n+1,ts => do
    let (s,t) ← text ts
    guard (Objects.Dates.ForbiddenYear.parse s).isSome
    match t with
    | ⟨.rb,_⟩::rest => return ([s],rest)
    | ⟨.comma,_⟩::rest =>
      let (ss,tail) ← inputs n rest
      return (s::ss,tail)
    | _ => none

def expression (x : String) : Reader Mode := fun t => do
  if let some ts := take [.word "Date",.dot,.word "parse",.lp,.word x,.rp] t then
    return (.parse,ts)
  return (.construct,← DateCoercion.call x (← take [.plus] t))

def parse (ts : Tokens) : Option Program := do
  let (list,t) ← localName (← take [.word "const"] ts)
  guard (!DateCoercion.reserved.contains list)
  let (ss,t) ← inputs 8 (← take [.eq,.lb] t)
  let (x,t) ← localName (← take [.semi,.word "for",.lp,.word "const"] t)
  guard (x != list && !DateCoercion.reserved.contains x)
  let t ← take [.word "of",.word list,.rp,.lc] t
  let (mode,t) ← expression x (← same t)
  let (nan,t) ← match (← take [.comma] t) with
    | ⟨.word "NaN",_⟩::rest => some (true,rest)
    | ⟨.number 0,_⟩::rest => some (false,rest)
    | _ => none
  let [] ← take [.rc] (← endAssert t) | none
  return ⟨ss,mode,nan⟩

end JsProof.Test262.DateYearZero
