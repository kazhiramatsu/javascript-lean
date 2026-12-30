import Test262RegExpExecSliceRun

/-! No shadowing of the captured const, function or formal. The local
result must dominate both indexed reads in the return expression. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpExecSlice
open Objects
open StringScripts (World)
open Values (Text Datum)
open RegExpBorrowedText (Header Literal Call)
open RegExpSteps (ops)
open RegExpTextScan (Tokens Reader)
open RegExpBorrowedText.Parser (start clean close rows)

abbrev lexAll := RegExpTextScan.lexAll

def result (f : Header) : Reader String
  | .basic (.word "const") :: .basic (.word name) :: .basic .gt ::
      .basic (.word arg) :: .basic .dot :: .basic (.word "exec") :: .basic .lp ::
      .basic (.word subject) :: .basic .rp :: .basic .semi :: rest => do
    guard (arg = f.formal ∧ subject = f.textName)
    guard (clean (name :: f.names))
    return (name,rest)
  | _ => none

def projectRead (name : String) : Tokens → Option Tokens
  | .basic (.word "return") :: .basic (.word test) :: .basic (.word "?") ::
      .basic .lb :: .basic (.word fst) :: .basic .lb :: .basic (.decimal 0) ::
      .basic .rb :: .basic .comma :: .basic (.word snd) :: .basic .dot ::
      .basic (.word "index") :: .basic .rb :: .basic .colon :: .basic (.word "null") ::
      .basic .semi :: .basic .rc :: rest => do
    guard (test = name ∧ fst = name ∧ snd = name)
    return rest
  | _ => none

def pair : Reader Expected
  | .basic .lb :: .basic (.text s) :: .basic .comma :: .basic (.decimal n) ::
      .basic .rb :: rest => do
    guard (Strings.allowed s && decide (n ≤ 9007199254740991))
    return (.pair s n,rest)
  | _ => none

def expected (method : String) : Reader Expected
  | .basic (.word "null") :: t => if method = "sameValue" then some (.null,t) else none
  | ts => if method = "compareArray" then pair ts else none

def row (f : Header) (label : String) : Reader Row
  | .basic (.word "assert") :: .basic .dot :: .basic (.word method) :: .basic .lp ::
      .basic (.word fn) :: .basic .lp :: .literal src flags :: .basic .rp ::
      .basic .comma :: rest => do
    let re : Literal := ⟨src,flags⟩
    guard (fn = f.name ∧ (compile re).isSome = true)
    let (e,t) ← expected method rest
    return (⟨label,re,e⟩,← close t)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (f,t) ← start ts
  guard f.extra.isNone
  let (name,t) ← result f t
  let rest ← projectRead name t
  let rs ← rows (row f name) rest.length rest
  guard (!rs.isEmpty)
  return ⟨f,rs⟩

end JsProof.Test262.RegExpExecSlice
