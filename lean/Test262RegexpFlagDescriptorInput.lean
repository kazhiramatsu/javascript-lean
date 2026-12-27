import Test262RegexpFlagDescriptorRun

/-! Resolve the receiver alias and the property in every observation.
The comparison in the loop uses the same string as the initial own test.
Line-sensitive ASI is limited to the zero initializer before for. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 11500

namespace JsProof.Test262.RegexpFlagDescriptor.Parser
open TypedArrayBrands (Tokens Reader)
open RegexpFlagProperty (Site)
open BigIntMethod.Parser (close blockEnd)
open SymbolDescriptor.Parser (flag)

def kinds (zero : Bool) : Lex.Tokens → Tokens
  | [] => []
  | t :: ts =>
    let ends := match t.kind with | .decimal 0 => true | _ => false
    let starts := match t.kind with | .word "for" => true | _ => false
    let rest := t.kind :: kinds ends ts
    if zero && t.line && starts then .semi :: rest else rest

def test (alias method : String) : Reader (Site × Bool)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: .dot ::
      .word label :: .lp :: .text property :: .rp :: .comma :: xs => do
    guard (alias = name ∧ label = method)
    let s ← RegexpFlagProperty.Parser.resolve property
    let (b,tail) ← flag xs
    return ((s,b),← close none tail)
  | _ => none

def remove (alias : String) (s : Site) (present : Bool) : Tokens → Option Program
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "delete" ::
      .word name :: .dot :: .word key :: .comma :: xs => do
    guard (alias = name ∧ key = s.spelling)
    let (deleted,tail) ← flag xs
    let ((other,last),[]) ← test alias "hasOwnProperty" (← close none tail) | none
    guard (other.spelling = s.spelling)
    return .remove s present deleted last
  | _ => none

def action (alias : String) (s : Site) : Reader String
  | .word "var" :: .word count :: .gt :: .decimal 0 :: .semi ::
    .word "for" :: .lp :: .word "var" :: .word bound :: .word "in" :: .word name ::
    .rp :: .lc :: .word "if" :: .lp :: .word tested :: .equal true false ::
    .text property :: .rp :: .lc :: .word updated :: .question :: xs => do
    guard (Realm.scriptIdentifier count && Realm.scriptIdentifier bound)
    guard (alias = name ∧ alias ≠ count ∧ alias ≠ bound ∧ count ≠ bound)
    guard (updated = count ∧ tested = bound ∧ property = Assignments.ascii s.spelling)
    let .rc :: rest ← blockEnd xs | none
    return (count,rest)
  | _ => none

def loop (alias : String) (s : Site) (present : Bool) (ts : Tokens) : Option Program := do
  let ((other,visible),xs) ← test alias "propertyIsEnumerable" ts
  guard (other.spelling = s.spelling)
  let (count,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name ::
       .comma :: .decimal n :: more) ← action alias s xs | none
  guard (count = name)
  let [] ← close none more | none
  return .loop s present visible n

end JsProof.Test262.RegexpFlagDescriptor.Parser
