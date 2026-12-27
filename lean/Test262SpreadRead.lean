import Test262SpreadInputs

/-! The harness call is parsed in full. An error check must execute an
array expression, an invocation of an empty function or its construction.
A normal call tests its actual arguments, then updates the call counter.
The array variant delivers its elements using pristine Function#apply. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.SpreadScripts
open Values

namespace Parser
open Assignments.Parser

private def exception : Reader Failure
  | .word "Test262Error" :: xs => some (.test,xs)
  | .word "TypeError" :: xs => some (.typeError,xs)
  | .word "ReferenceError" :: xs => some (.reference,xs)
  | _ => none

private def expression : Reader (Form × List Slot)
  | .lb :: xs => do
    let (items,.rb :: .semi :: rest) ← slots xs.length xs | none
    return ((.array,items),rest)
  | .lp :: .word "function" :: .lp :: .rp :: .lc :: .rc :: .lp :: xs => do
    let (items,.rp :: .rp :: .semi :: rest) ← slots xs.length xs | none
    return ((.call,items),rest)
  | .word "new" :: .word "function" :: .lp :: .rp :: .lc :: .rc :: .lp :: xs => do
    let (items,.rp :: .semi :: rest) ← slots xs.length xs | none
    return ((.construct,items),rest)
  | _ => none

private def check : Reader Test
  | .word "arguments" :: .dot :: .word "length" :: .comma :: .decimal n ::
    .rp :: .semi :: xs => some (.length n,xs)
  | .word "arguments" :: .lb :: .decimal i :: .rb :: .comma :: .decimal n ::
    .rp :: .semi :: xs => some (.index i n,xs)
  | .word "target" :: .comma :: .word "source" :: .rp :: .semi :: xs => some (.alias,xs)
  | _ => none

private def callback : Nat → Reader (List Test × Nat)
  | _+1, .word "callCount" :: .sign false :: .gt :: .decimal n :: .semi :: .rc :: xs =>
    some (([],n),xs)
  | n+1, .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (t,more) ← check xs
    let ((tail,bump),rest) ← callback n more
    return ((t :: tail,bump),rest)
  | _, _ => none

private def invocation (construct : Bool) : Reader (Form × List Slot)
  | .dot :: .word "apply" :: .lp :: .word "null" :: .comma :: .lb :: xs => do
    guard (!construct)
    let (items,.rb :: .rp :: .rp :: .semi :: rest) ← slots xs.length xs | none
    return ((.apply,items),rest)
  | .lp :: xs => do
    let (items,.rp :: tail) ← slots xs.length xs | none
    match construct,tail with
    | true,.semi :: rest => return ((.construct,items),rest)
    | false,.rp :: .semi :: rest => return ((.call,items),rest)
    | _,_ => none
  | _ => none

private def actual (env : Setup) (construct : Bool) : Tokens → Option Statement
  | .word "function" :: .lp :: .rp :: .lc :: xs => do
    let ((body,bump),tail) ← callback xs.length xs
    guard (!body.isEmpty)
    match env with
    | .source _ => pure ()
    | _ => guard (body.all (fun t => match t with | .alias => false | _ => true))
    let ((form,items),.word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word "callCount" :: .comma :: .decimal count :: .rp :: .semi :: []) ←
      invocation construct tail | none
    return ⟨env,form,items,.returns body bump count⟩
  | _ => none

private def statement (env : Setup) : Tokens → Option Statement
  | .word "assert" :: .dot :: .word "throws" :: .lp :: xs => do
    let (e,.comma :: .word "function" :: .lp :: .rp :: .lc :: tail) ← exception xs | none
    let ((form,items),.rc :: .rp :: .semi :: []) ← expression tail | none
    return ⟨env,form,items,.raises e⟩
  | .word "var" :: .word "callCount" :: .gt :: .decimal 0 :: .semi :: .lp :: xs =>
    actual env false xs
  | .word "var" :: .word "callCount" :: .gt :: .decimal 0 :: .semi :: .word "new" :: xs =>
    actual env true xs
  | _ => none

private def known (env : Setup) : Slot → Bool
  | .spread (.source _) => match env with | .source _ => true | _ => false
  | .spread .iter => match env with | .custom _ => true | _ => false
  | _ => true

def read (xs : Tokens) : Option Statement := do
  let (env,rest) ← setup xs
  let s ← statement env rest
  guard (s.slots.all (known env))
  guard (s.slots.any (fun slot => match slot with | .atom _ => false | _ => true))
  return s

end Parser

def parse (ts : Source.Tokens) : Option (List Statement) := do
  let s ← Parser.read (ts.map Source.Token.kind)
  return [s]

theorem parse_single {ts : Source.Tokens} {ss : List Statement}
    (parsed : parse ts = some ss) :
    ∃ s, ss = [s] ∧ Parser.read (ts.map Source.Token.kind) = some s := by
  unfold parse at parsed
  cases read : Parser.read (ts.map Source.Token.kind) with
  | none => rw [read] at parsed; cases parsed
  | some s => rw [read] at parsed; cases parsed; exact ⟨s,rfl,rfl⟩

end JsProof.Test262.SpreadScripts
