import Test262IteratorRealmErrorRun

/-! A single host-created global is named in the source. The
expected TypeError and the receiver of each method lookup are
read separately. No portal substitutions or computed names. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorRealmError
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume lines bool)
open IteratorRealms (Side)
open IteratorPlan (Method)

abbrev lexAll := IteratorAdapt.lexAll

def guest : Reader String
  | .word "const" :: .word name :: .eq :: ts => do
    guard (BoundInvocation.identifier name)
    return (name,← consume [.word "$262",.dot,.word "createRealm",.lp,.rp,.dot,.word "global",.semi] ts)
  | _ => none

def expect (global : String) : Reader Side
  | .word "TypeError" :: .comma :: ts => some (.main,ts)
  | .word name :: .dot :: .word "TypeError" :: .comma :: ts => do
    guard (global == name)
    return (.guest,ts)
  | _ => none

def finish : Input → Option Input
  | .rp :: .semi :: ts | .comma :: .str _ :: .rp :: .semi :: ts
  | .comma :: .str _ :: .comma :: .rp :: .semi :: ts
  | .comma :: .word "TypeError" :: .rp :: .semi :: ts => some ts
  | _ => none

def claim (global it : String) (r : Side) (ts : Input) : Option (Claim × Input) := do
  let (wanted,t) ← expect global (← consume [.word "assert",.dot,.word "throws",.lp] ts)
  let (m,t) ← match r with
    | .main => do
      let .word method :: .lp :: .rp :: t ← consume [.lp,.rp,.arrow,.word it,.dot] t | none
      some (← Method.ofName method,t)
    | .guest => do
      let .word method :: t ← consume [.word global,.dot,.word "Iterator",.dot,.word "prototype",
        .dot] t | none
      some (← Method.ofName method,← consume [.dot,.word "bind",.lp,.word it,.rp] t)
  guard (callbackMethod m)
  return (⟨m,wanted⟩,← finish t)

def decode (ts : Input) : Option Program := do
  let (g,t) ← guest ts
  let .word b :: t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word "TypeError",
    .word "!==",.word g,.dot,.word "TypeError",.comma] t | none
  let .word "const" :: .word i :: .eq :: t ← PrototypeGlobals.finish t | none
  guard (distinct [g,i])
  let t ← consume [.lb,.rb,.dot,.word "values",.lp,.rp,.semi] t
  let (a,t) ← claim g i .main t
  let (b2,[]) ← claim g i .guest t | none
  return ⟨← bool b,a,b2⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorRealmError
