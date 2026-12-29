import Test262JSONInheritedRun

/-! The installation and cleanup must refer to the same property.
Verify the callback's delete on this and its returned binding before
reading each assertion against the binding initialized by JSON.parse. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.JSONInherited
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open JSONInspection

abbrev lexAll := JSONReviver.lexAll

def site : Reader Site
  | .word "Object" :: .dot :: .word "prototype" :: .dot :: .word field :: ts =>
    some (.obj field,ts)
  | .word "Array" :: .dot :: .word "prototype" :: .lb :: .number i :: .rb :: ts =>
    some (.arr i,ts)
  | _ => none

def own : Reader Site
  | .word "this" :: .dot :: .word field :: ts => some (.obj field,ts)
  | .word "this" :: .lb :: .number i :: .rb :: ts => some (.arr i,ts)
  | _ => none

def asserted (op : Reader Site) (field : Site) (ts : Input) : Option Input := do
  let (target,ts) ← op (← consume [.word "assert",.lp,.word "delete"] ts)
  guard (target = field)
  consume [.rp,.semi] ts

def parse (tokens : Runtime.Tokens) : Option Program := do
  let (field,.eq :: ts) ← site (← JSONReviver.separated tokens) | none
  guard field.safe
  let (lit,.semi :: ts) ← JSONDirect.literal ts | none
  let (p,ts) ← params ts
  let (trigger,.lc :: ts) ← condition p.key ts | none
  let .rc :: ts ← asserted own field ts | none
  let ts ← asserted site field (← complete p ts)
  let tests ← queries p.result (ts.length+1) ts
  guard (!tests.isEmpty)
  return ⟨field,lit,p.body,trigger,tests⟩

end JsProof.Test262.JSONInherited
