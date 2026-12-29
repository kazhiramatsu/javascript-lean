import Test262DateDisplayYearRun
import Test262DateAppearanceRead

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateDisplayYear
open JsProof.Test262.Runtime (Tokens)
open Objects.Dates.Display (Style)
open ProtoRealm.Read (take word Reader)
open EnumerateOwnFlag (localName text endAssert)
open ArrayLengthRestore (same)

abbrev lexAll := DateAppearance.lexAll

structure Binding where
  name : String
  method : Style
  input : Values.Text

def declarations : Nat → List String → Reader (List Binding)
  | 0,_,_ => none
  | k+1,seen,⟨.word "var",_⟩::t => do
    let (name,t) ← localName t
    guard (!seen.contains name)
    let (src,t) ← text (← take [.eq,.lp,.word "new",.word "Date",.lp] t)
    let (fn,t) ← word (← take [.rp,.rp,.dot] t)
    let method ← DateDisplayRealm.style fn
    let (more,t) ← declarations k (name::seen) (← take [.lp,.rp,.semi] t)
    return (⟨name,method,src⟩::more,t)
  | _+1,_,t => some ([],t)

def assertions : List Binding → Tokens → Option Program
  | [],[] => some []
  | [],_ => none
  | b::bs,t => do
    let t ← take [.word b.name,.dot,.word "split",.lp,.str [32],.rp,
      .lb,.number 3,.rb,.comma] (← same t)
    let (y,t) ← text t
    return ⟨b.method,b.input,y⟩::(← assertions bs (← endAssert t))

def readAs (zone : Bool) (ts : Tokens) : Option Program := do
  let (xs,t) ← declarations 9 ["Date","assert","String"] ts
  guard (!xs.isEmpty && xs.all (fun b => supports zone b.method))
  assertions xs t

abbrev parse := readAs false

end JsProof.Test262.DateDisplayYear
