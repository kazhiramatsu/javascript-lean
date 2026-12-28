import Test262DescriptorFactoryRun

/-! A descriptor factory is an anonymous zero-argument ordinary getter
whose entire body returns an anonymous constant, reader or writer
function. The inner body is parsed by the existing descriptor reader.
Disallow a reference to the outer implicit arguments in captured writes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DescriptorFactory
open DescriptorScripts (Body ordinaryName localName)
open DescriptorScripts.Parser (Tokens Reader fieldKey functionBody statement)

def allowed : Body → Bool
  | .constant _ | .returnsArguments | .empty => true
  | .write x | .read x => x != "arguments" && x != "eval"
  | _ => false

def factory : Reader Item
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word x ::
      .comma :: .text k :: .comma :: .lc :: .word "get" :: .colon ::
      .word "function" :: .lp :: .rp :: .lc :: .word "return" ::
      .word "function" :: ts => do
    guard (localName x && (k == Assignments.ascii "get" || k == Assignments.ascii "set"))
    let (body,.semi :: .rc :: .rc :: .rp :: .semi :: xs) ← functionBody ts | none
    guard (allowed body)
    return (.factory x k body,xs)
  | _ => none

def definition : Reader Item
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word x ::
      .comma :: .text k :: .comma :: .word d :: .rp :: .semi :: ts => do
    guard (localName x && localName d && ordinaryName k)
    return (.apply ⟨false,x,k,d⟩,ts)
  | .word "Object" :: .dot :: .word "defineProperties" :: .lp :: .word x ::
      .comma :: .lc :: ts => do
    let (k,.colon :: .word d :: .rc :: .rp :: .semi :: rest) ← fieldKey ts | none
    guard (localName x && localName d && ordinaryName k)
    return (.apply ⟨true,x,k,d⟩,rest)
  | _ => none

def one (ts : Tokens) : Option (Item × Tokens) := do
  if let some item := factory ts then return item
  if let some item := definition ts then return item
  let (s,rest) ← statement ts
  return (.regular s,rest)

def collect : Nat → Tokens → Option (List Item)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (s,rest) ← one ts
    return s::(← collect n rest)

def parse (ts : Lex.Tokens) : Option (List Item) := do
  guard (DescriptorScripts.contiguous ts)
  let p ← collect ts.length (ts.map Lex.Token.kind)
  guard (selected p)
  return p

theorem parsed {ts p} (ok : parse ts = some p) :
    DescriptorScripts.contiguous ts = true ∧
    collect ts.length (ts.map Lex.Token.kind) = some p ∧ selected p = true := by
  obtain ⟨first,tail⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨items,read,valid⟩ := Objects.Assign.bind_some_iff.mp tail
  obtain ⟨use,eq⟩ := DescriptorScripts.guard_then.mp valid
  cases eq
  exact ⟨first,read,use⟩

end JsProof.Test262.DescriptorFactory
