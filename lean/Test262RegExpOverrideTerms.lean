import Test262RegExpOverrideRun
import Test262RegExpInvalidRead
import Test262RegExpCopyInput

/-! A single optional primitive binding can supply the override.
A fresh ordinary object must occur in the argument position so that
its allocation follows evaluation of the inner regular expression. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpOverride.Parser
open TypedArrayBrands (Tokens Reader)
open Objects.RegExpDispatch (Mode)

abbrev Binding := Option (String × Argument)

def scalar : Reader Argument
  | .text s :: ts => some (.text s,ts)
  | .decimal n :: ts => if n ≤ 9 then some (.number n,ts) else none
  | _ => none

def declaration : Reader Binding
  | .word "var" :: .word name :: .gt :: ts => do
    guard (RegExpIdentity.Parser.localName ["SyntaxError","Test262Error","__proto__"] name)
    let (x,.semi :: rest) ← scalar ts | none
    return (some (name,x),rest)
  | ts => some (none,ts)

def arg : Binding → Reader Argument
  | none,.lc :: .rc :: tail => some (.emptyObject,tail)
  | none,ts => scalar ts
  | some (name,x),.word y :: ts => if name = y then some (x,ts) else none
  | _,_ => none

def mode : Reader Mode
  | .word "new" :: .word "RegExp" :: .lp :: ts => some (.construct,ts)
  | .word "RegExp" :: .lp :: ts => some (.call,ts)
  | _ => none

def invocation (localVar : Binding) (ts : Tokens) : Option Program := do
  let (kind,ts) ← mode ts
  let (x,.comma :: ts) ← RegExpCopy.Parser.origin ts | none
  let (y,.rp :: ts) ← arg localVar ts | none
  RegExpInvalid.Parser.handler ts
  return ⟨x,kind,y⟩

end JsProof.Test262.RegExpOverride.Parser
