import Test262DateForwardRun
import Test262DateAppearanceRead

/-!
The constructor argument vector must be exactly the seven distinct
formals, in order. An omitted actual and a missing argument in the
constructor text have different semantics. The latter is rejected.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateForward
open JsProof.Test262.Runtime (Tokens Lexeme)
open ProtoRealm.Read (take Reader)
open EnumerateOwnFlag (localName endAssert)
open ArrayLengthRestore (natural same)

abbrev lexAll := DateAppearance.lexAll

def name (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← localName ts
  guard (x != "Date" && x != "NaN" && x != "Test262Error")
  return (x,t)

def parameters : Nat → Reader (List Lexeme)
  | 0,t => do
    let (a,t) ← name t
    return ([.word a],← take [.rp] t)
  | n+1,t => do
    let (a,t) ← name t
    let (rest,t) ← parameters n (← take [.comma] t)
    guard (!rest.contains (.word a))
    return (.word a::.comma::rest,t)

def declaration (ts : Tokens) : Option (String × String × Tokens) := do
  let (fn,t) ← name (← take [.word "function"] ts)
  let (args,t) ← parameters 6 (← take [.lp] t)
  let ⟨.word "new",false⟩::t ← take [.lc,.word "return"] t | none
  let t ← take ([.word "Date",.lp] ++ args ++
    [.rp,.dot,.word "valueOf",.lp,.rp,.semi,.rc,.word "var"]) t
  let (x,t) ← name t
  guard (x != fn)
  return (fn,x,← take [.semi] t)

def expected : Reader (Option Nat)
  | ⟨.word "NaN",_⟩::t => some (none,t)
  | t => do
    let (x,t) ← natural t
    return (some x,t)

def row (fn x : String) (ts : Tokens) : Option (Row × Tokens) := do
  let (args,t) ← DateAppearance.digits 6 (← take [.word x,.eq,.word fn,.lp] ts)
  let t ← same (← take [.semi] t)
  let (e,t) ← expected (← take [.word x,.comma] t)
  return (⟨args,e⟩,← endAssert t)

def rows (fn x : String) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (a,t) ← row fn x t
    return a::(← rows fn x n t)

def parse (ts : Tokens) : Option Program := do
  let (fn,x,t) ← declaration ts
  let p ← rows fn x 30 t
  guard (!p.isEmpty)
  return p

end JsProof.Test262.DateForward
