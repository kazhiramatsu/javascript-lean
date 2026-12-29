import Test262DescriptorCaptureRun

/-! Anonymous IIFEs may capture their own arguments in an outer
binding or return them directly. Calls by name with scalar actuals
are admitted only if the current closure returns arguments. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorCapture
open DescriptorScripts (localName ordinaryName undef)
open DescriptorScripts.Parser (Tokens Reader formals actualList invocationTail)
open Assignments (ascii)

abbrev lexAll := SearchScripts.lexAll

def binding (x : String) := localName x && x != "arguments" && x != "eval"

def endReturn : Tokens → Option Tokens
  | .semi :: .rc :: xs | .rc :: xs => some xs
  | _ => none

def escaped : Reader Command
  | .lp :: .word "function" :: .lp :: ts => do
    let (names,.lc :: .word dest :: .gt :: .word "arguments" :: tail) ← formals ts.length ts | none
    guard (binding dest && names.all binding && !names.contains dest)
    let (items,.semi :: rest) ← invocationTail (← endReturn tail) | none
    return (⟨.fresh,.assign dest (.actuals items)⟩,rest)
  | .word "var" :: .word dest :: .gt :: .word "function" :: .lp :: ts => do
    let (names,.lc :: .word "return" :: .word "arguments" :: tail) ← formals ts.length ts | none
    guard (binding dest && names.all binding)
    let after ← endReturn tail
    match after with
    | .lp :: args =>
      let (items,.semi :: rest) ← actualList args.length args | none
      return (⟨.fresh,.declare dest (some (.actuals items))⟩,rest)
    | .semi :: rest =>
      return (⟨.base,.declare dest (some (.closure .returnsArguments))⟩,rest)
    | _ => none
  | .word "var" :: .word dest :: .gt :: .word fn :: .lp :: args => do
    guard (binding dest && binding fn && dest != fn)
    let (items,.semi :: rest) ← actualList args.length args | none
    return (⟨.named fn,.declare dest (some (.actuals items))⟩,rest)
  | .word "Object" :: .dot :: .word "defineProperties" :: .lp :: .word x :: .comma ::
    .lc :: .word key :: .colon :: .lc :: .word attr :: .colon :: .word fn :: .lp :: args => do
    guard (binding x && binding fn && x != fn && ordinaryName (ascii key))
    guard (["writable","enumerable","configurable"].contains attr)
    let (items,.rc :: .rc :: .rp :: .semi :: rest) ← actualList args.length args | none
    let record := DescriptorScripts.Expr.field .literal (ascii attr) (.actuals items)
    let attrs := DescriptorScripts.Expr.field .literal (ascii key) record
    return (⟨.named fn,.act (.evaluate (.apply .defineMany (.name x) attrs undef))⟩,rest)
  | _ => none

def collect : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    if let some (q,rest) := escaped xs then return q :: (← collect n rest)
    let (stmt,rest) ← DescriptorScripts.Parser.statement xs
    return ⟨.base,stmt⟩ :: (← collect n rest)

def active : Command → Bool
  | ⟨.base,_⟩ => false
  | _ => true

def parse (ts : Lex.Tokens) : Option Program := do
  guard (DescriptorScripts.contiguous ts)
  let p ← collect ts.length (ts.map Lex.Token.kind)
  guard (p.any active && DescriptorScripts.obligation (p.map Command.stmt))
  return p

theorem parsed {ts p} (ok : parse ts = some p) :
    DescriptorScripts.contiguous ts = true ∧ p.any active = true ∧
    DescriptorScripts.obligation (p.map Command.stmt) = true := by
  obtain ⟨intact,next⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨_,_,last⟩ := Objects.Assign.bind_some_iff.mp next
  obtain ⟨included,eq⟩ := DescriptorScripts.guard_then.mp last
  cases eq
  exact ⟨intact,Bool.and_eq_true_iff.mp included⟩

end JsProof.Test262.DescriptorCapture
