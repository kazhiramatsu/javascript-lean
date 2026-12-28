import Test262RegExpEscapeLoopScan
import Test262RegExpEscapeLoopRun

/-! A substitution has exactly one checked expression. Parse its
entire spelling, including the final brace and any literal tail. A
diagnostic may interpolate only a known primitive string binding. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpEscapeLoop.Parser
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open RegExpEscape.Parser (term)

def sectionText : Text → Option (Text × Option Text)
  | [] => some ([],none)
  | 36 :: 123 :: xs => some ([],some xs)
  | 36 :: _ => none
  | 92 :: 92 :: xs => do
    let (s,t) ← sectionText xs
    return (92 :: s,t)
  | 92 :: _ => none
  | x :: xs => do
    let (s,t) ← sectionText xs
    return (x :: s,t)

def plain (raw : Text) : Option Text := do
  let (s,none) ← sectionText raw | none
  return s

def interpolate (expression : String) (raw : Text) : Option Template := do
  let (before,some rest) ← sectionText raw | none
  let expected := Assignments.ascii (expression ++ "}")
  guard (rest.take expected.length = expected)
  return ⟨before,← plain (rest.drop expected.length)⟩

def diagnostic (name : Option String) (raw : Text) :=
  (plain raw).isSome || name.any (fun n => (interpolate n raw).isSome)

def finish (name : Option String) : Tokens → Option Tokens
  | .comma :: .word "`" :: .text raw :: .rp :: .semi :: xs =>
    if diagnostic name raw then some xs else none
  | .comma :: .text _ :: .rp :: .semi :: xs
  | .rp :: .semi :: xs => some xs
  | _ => none

def probes (name : String) : Reader Probe
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "RegExp" :: .dot ::
      .word "escape" :: .lp :: .word "`" :: .text x :: .rp :: .comma ::
      .word "`" :: .text y :: ts => do
    return (⟨← interpolate name x,← interpolate name y⟩,← finish (some name) ts)
  | _ => none

def whole (raw : Text) (names : List String) : Option String :=
  names.find? (fun n => (interpolate n raw).isSome)

def assertion (used : List String) (ts : Tokens) : Option (Stmt × Tokens) := do
  let .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "RegExp" :: .dot ::
    .word "escape" :: .lp :: input := ts | none
  match input with
  | .word "`" :: .text raw :: _ =>
    let n ← whole raw used
    let (q,tail) ← probes n ts
    return (.use n (.whole q),tail)
  | _ =>
    let (x,.rp :: .comma :: rest) ← term used input | none
    let (y,tail) ← term used rest
    return (.core (.same x y),← finish none tail)

theorem doubled (xs : Text) :
    sectionText (92 :: 92 :: xs) =
      (sectionText xs).bind (fun p => some (92 :: p.1,p.2)) := rfl

theorem extra (xs : Text) : plain (36 :: 123 :: xs) = none := rfl

end JsProof.Test262.RegExpEscapeLoop.Parser
