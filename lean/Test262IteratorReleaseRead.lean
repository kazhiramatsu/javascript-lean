import Test262IteratorReleaseTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorRelease
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume lines)

abbrev lexAll := IteratorAdapt.lexAll

def exceptional (err : Option String) (it fn : String) (pre : Option Reading)
    (ts : Input) : Option (Block × Input) := do
  let (kind,t) ← IteratorLazy.assertion err it fn none ts
  let (post,.rc :: tail) ← reading it t | none
  return (⟨pre,[.error kind,.field post]⟩,tail)

def block (names : Names) (array : String) (ts : Input) : Option (Block × Input) := do
  let (fn,t) ← IteratorLazy.outer names.scope array ts
  let .word "const" :: .word x :: .eq :: t := t | none
  let scope := x :: fn :: array :: names.scope
  guard (distinct scope)
  if let .word "new" :: t := t then
    let (pre,t) ← before x (← consume [.word names.cls,.lp,.rp,.semi] t)
    if let .word "assert" :: _ := t then return ← exceptional names.error x fn pre t
    let .word "const" :: .word helper :: .eq :: t := t | none
    guard (distinct (helper::scope))
    let t ← consume [.word fn,.lp,.word x,.rp,.semi] t
    return ← requests ⟨some x,helper,helper::scope,none⟩ pre t
  let t ← consume [.word fn,.lp,.word "new",.word names.cls,.lp,.rp,.rp,.semi] t
  requests ⟨none,x,scope,none⟩ none t

def blocks (names : Names) (array : String) : Nat → Input → Option (List Block)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (b,t) ← block names array ts
    return b :: (← blocks names array n t)

def decode (ts : Input) : Option Program := do
  let ((names,spec),t) ← declarations ts
  let ((array,ms),t) ← actions names t
  let b :: bs ← blocks names array 4 t | none
  return ⟨spec,ms,b::bs⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorRelease
