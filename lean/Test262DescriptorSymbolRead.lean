import Test262DescriptorSymbolRun

/-! Specialized checks for symbol membership and the explicit
Object.prototype.propertyIsEnumerable.call route. All surrounding
statements go through the existing descriptor parser. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorSymbol
open DescriptorScripts (localName)
open DescriptorScripts.Parser (Tokens Reader)

abbrev lexAll := SearchScripts.lexAll

def finish : Tokens → Option (Bool × Tokens)
  | .comma :: .word b :: .comma :: .text _ :: .rp :: .semi :: rest
  | .comma :: .word b :: .rp :: .semi :: rest => do
    guard (b == "true" || b == "false")
    return (b == "true",rest)
  | _ => none

def assertion : Reader Command
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word k :: .word "in" :: .word x ::
      xs => do
    guard (localName k && localName x)
    let (b,tail) ← finish xs
    return (.has k x b,tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word "Object" :: .dot :: .word "prototype" :: .dot ::
      .word "propertyIsEnumerable" :: .dot :: .word "call" :: .lp ::
      .word x :: .comma :: .word k :: .rp :: xs => do
    guard (localName k && localName x)
    let (b,tail) ← finish xs
    let test := DescriptorScripts.Expr.apply .enumerable (.name x) (.name k) DescriptorScripts.undef
    return (.plain (.same false test (.scalar (.constant (.flag b)))),tail)
  | _ => none

def collect : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    if let some (a,tail) := assertion xs then
      return a :: (← collect n tail)
    let (stmt,tail) ← DescriptorScripts.Parser.statement xs
    return .plain stmt :: (← collect n tail)

def hasTest : Command → Bool
  | .has .. => true
  | _ => false

def parse (ts : Lex.Tokens) : Option Program := do
  guard (DescriptorScripts.contiguous ts)
  let p ← collect ts.length (ts.map Lex.Token.kind)
  guard (p.any hasTest)
  return p

theorem parsed {ts p} (ok : parse ts = some p) :
    DescriptorScripts.contiguous ts = true ∧ p.any hasTest = true := by
  obtain ⟨intact,next⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨_,_,last⟩ := Objects.Assign.bind_some_iff.mp next
  obtain ⟨included,eq⟩ := DescriptorScripts.guard_then.mp last
  cases eq
  exact ⟨intact,included⟩

end JsProof.Test262.DescriptorSymbol
