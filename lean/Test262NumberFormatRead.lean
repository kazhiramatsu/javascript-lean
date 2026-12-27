import Test262NumberFormatSyntax

/-!
A direct call with a signed receiver needs parentheses. This keeps a
leading unary minus outside the result of a bare member call. Bare
function callbacks, counter writes and catch bodies have no arbitrary
statement injection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)

namespace Read

def allowed (name : String) := ["n","p","p1","p2","fd","fd1","fd2"].contains name

def ref : Reader Input := fun t => do
  let (x,t) ← word t
  guard (allowed x)
  return (.variableRef x,t)

def field : Reader Form := fun t => do
  if let some t := take [.rc] t then return (.simple,t)
  if let some t := take [.word "valueOf",.colon,.word "undefined",.comma,
      .word "toString",.colon,.word "undefined",.rc] t then return (.noMethods,t)
  let (x,t) ← word t
  guard (x == "valueOf" || x == "toString")
  let t ← take [.colon,.word "function",.lp,.rp,.lc] t
  if let some t := take [.word "throw",.word "new",.word "Test262Error",.lp,.rp,.semi,
      .rc,.rc] t then return (.throws (x == "toString"),t)
  guard (x == "valueOf")
  let t ← take [.word "calls",.next,.semi,.word "return",.word "Infinity",.semi,.rc,.rc] t
  return (.count,t)

def object : Reader Input := fun t => do
  if let some t := take [.lc] t then
    let (f,t) ← field t
    return (.object f,t)
  if let some t := take [.lb] t then
    if let some t := take [.rb] t then return (.object (.array none),t)
    let (n,t) ← number t
    return (.object (.array (some n)),← take [.rb] t)
  let t ← take [.word "function",.lp,.rp,.lc,.rc] t
  return (.object .function,t)

def input : Reader Input := fun t => do
  if let some t := take [.word "Number",.dot,.word "prototype"] t then return (.proto,t)
  if let some t := take [.word "new",.word "Number",.lp] t then
    let (d,t) ← datum t
    return (.box d,← take [.rp] t)
  if let some t := take [.word "Symbol",.lp] t then
    let t := ((text t).map Prod.snd).getD t
    return (.symbol,← take [.rp] t)
  if let some (d,t) := datum t then return (.value d,t)
  if let some t := take [.word "Number"] t then return (.ctor,t)
  ref t <|> object t

def receiver : Reader Input := fun t => do
  if let some t := take [.lp] t then
    let (a,t) ← input t
    return (a,← take [.rp] t)
  if let some t := take [.word "Number",.dot,.word "prototype"] t then return (.proto,t)
  if let some t := take [.word "NaN"] t then return (.value (.number .nan),t)
  if let some t := take [.word "Infinity"] t then return (.value (.number .posInfinity),t)
  if let some t := take [.word "Number",.dot,.word "NaN"] t then return (.value (.number .nan),t)
  ref t

def param (m : Method) (via : Bool) : Reader Input := fun t => do
  if let some t := take [.rp] t then return (.value .undef,t)
  guard (decide (m ≠ .toString))
  let t ← if via then take [.comma] t else some t
  let (a,t) ← input t
  return (a,← take [.rp] t)

def fromCall (way : Route) (m : Method) : Reader Request := fun t => do
  let (self,t) ← input (← take [.dot,.word "call",.lp] t)
  let (arg,t) ← param m true t
  return (⟨m,way,self,arg⟩,t)

def aliasMethod : Reader Method := fun t => do
  let (m,t) ← method t
  guard (decide (m = .toPrecision ∨ m = .toExponential))
  return (m,t)

def request : Reader Request := fun t => do
  if let some (m,t) := aliasMethod t then return ← fromCall .detached m t
  let (a,t) ← receiver t
  let (m,t) ← method (← take [.dot] t)
  if let some t := take [.lp] t then
    let (arg,t) ← param m false t
    return (⟨m,.direct,a,arg⟩,t)
  let .proto := a | none
  fromCall .through m t

def expected : Reader Check := fun t => do
  if let some (s,t) := text t then return (.text s,t)
  let (x,t) ← number (← take [.word "String",.lp] t)
  return (.stringOf x,← take [.rp] t)

def property : Reader Command := fun t => do
  let t ← take [.word "Number",.dot,.word "prototype",.dot,.word "toFixed",.dot] t
  if let some t := take [.word "length",.comma] t then
    let (n,t) ← number t
    return (.length n,t)
  let t ← take [.word "hasOwnProperty",.lp,.str (GeneratorMeta.ascii "length"),.rp,.comma] t
  let (.flag b,t) ← datum t | none
  return (.ownLength b,t)

def comparison : Reader Command := fun t => do
  if let some t := take [.word "calls",.comma] t then
    let (n,t) ← number t
    return (.count n,t)
  if let some t := take [.word "typeof"] t then
    let (req,t) ← request t
    let (s,t) ← text (← take [.comma] t)
    return (.test req (.typeOf s),t)
  if let some result := property t then return result
  let (req,t) ← request t
  let (check,t) ← expected (← take [.comma] t)
  return (.test req check,t)

def same : Reader Command := fun t => do
  let (cmd,t) ← comparison (← take [.word "assert",.dot,.word "sameValue",.lp] t)
  return (cmd,← label t)

def throws : Reader Command := fun t => do
  let (err,t) ← fault (← take [.word "assert",.dot,.word "throws",.lp] t)
  let t ← take [.comma] t
  if let some t := take [.lp,.rp,.arrow] t then
    let (req,t) ← request t
    return (.test req (.raises err),← label t)
  let (req,t) ← request (← take [.word "function",.lp,.rp,.lc] t)
  let t ← take [.semi,.rc] t <|> take [.rc] t
  return (.test req (.raises err),← label t)

end Read
end JsProof.Test262.NumberFormat
