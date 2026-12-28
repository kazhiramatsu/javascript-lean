import Test262ForwardFailureLex

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.ForwardFailure
open BoundInvocation (Input Reader distinct identifier)
open FunctionGate (method finalCall)

inductive Fixture where
  | plain
  | alias (global name : String)
  | created (global name : String)

def globalName : Fixture → Option String
  | .plain => none
  | .alias g _ | .created g _ => some g

def fixture : Reader Fixture
  | .word "var" :: .word g :: .eq :: .word "$262" :: .dot :: .word "createRealm" ::
    .lp :: .rp :: .dot :: .word "global" :: .semi :: .word "var" :: .word x :: .eq :: ts => do
    guard (distinct [g,x])
    match ts with
    | .word y :: .dot :: .word "Function" :: .dot :: .word "prototype" :: .dot ::
      .word "apply" :: .semi :: more => do
      guard (y == g)
      return (.alias g x,more)
    | .word "new" :: .word y :: .dot :: .word "Function" :: .lp :: .rp :: .semi :: more => do
      guard (y == g)
      return (.created g x,more)
    | _ => none
  | ts => some (.plain,ts)

def errorHome (env : Fixture) : Reader Home
  | .word "TypeError" :: .comma :: rest => some (.here,rest)
  | .word g :: .dot :: .word "TypeError" :: .comma :: rest => do
    guard (globalName env == some g)
    return (.other,rest)
  | _ => none

def route (env : Fixture) : Reader Route
  | .word "Reflect" :: .dot :: .word "apply" :: .lp :: ts => some (.reflected,ts)
  | .word "Function" :: .dot :: .word "prototype" :: .dot :: .word op ::
      .dot :: .word "call" :: .lp :: ts => do return (.native (← method op),ts)
  | .word x :: .dot :: .word op :: .lp :: ts => do
    match env with
    | .alias _ y => do
      guard (x == y && op == "call")
      return (.savedApply,ts)
    | .created _ y => do
      guard (x == y)
      return (.remoteFunction (← method op),ts)
    | .plain => none
  | _ => none

def arg : Reader Argument
  | .lb :: .rb :: ts => some (.array,ts)
  | .word "Symbol" :: .lp :: .str _ :: .rp :: ts => some (.value .symbol,ts)
  | ts => do
    if let .word x :: more := ts then
      if let some p := regexp x then return (.regexp p,more)
      if let some n := decimal x then return (.value (.scalar (.number n)),more)
    let (v,more) ← FunctionGate.literal ts
    return (.value v,more)

def argumentsOf : Nat → Reader (List Argument)
  | 0,_ => none
  | n+1,xs => do
    let (v,ts) ← arg xs
    match ts with
    | .rp :: .semi :: rest => return ([v],rest)
    | .comma :: more =>
      let (vs,rest) ← argumentsOf n more
      return (v::vs,rest)
    | _ => none

def probe (env : Fixture) : Reader Probe
  | .word "assert" :: .dot :: .word "throws" :: .lp :: ts => do
    let (home,.word "function" :: .lp :: .rp :: .lc :: xs) ← errorHome env ts | none
    let (op,more) ← route env xs
    let (values,.rc :: after) ← argumentsOf 32 more | none
    return (⟨⟨op,values⟩,home⟩,← finalCall after)
  | _ => none

def probes (env : Fixture) : Nat → Input → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (p,more) ← probe env xs
    return p::(← probes env n more)

end JsProof.Test262.ForwardFailure
