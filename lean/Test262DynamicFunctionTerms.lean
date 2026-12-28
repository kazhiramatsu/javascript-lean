import Test262DynamicFunctionRun

/-! Only literal initializers and closed toString methods are accepted.
The parser retains argument expression boundaries so conversion inside
an addition cannot be delayed until parameter assembly. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicFunction
open BoundInvocation (Input Reader)
open JsProof.Test262.Runtime (Tokens)

def stringMethod : Reader Method
  | .word "return" :: .str stem :: .plus :: .lp :: .increment :: .word x :: .rp :: rest => do
    guard (BoundInvocation.identifier x)
    return (.counter x stem,rest)
  | .word "return" :: ts => do
    let (v,rest) ← scalar ts
    return (.constant v,rest)
  | .word "throw" :: ts => do
    let (v,rest) ← scalar ts
    return (.raise v,rest)
  | .word x :: .eq :: ts => do
    guard (BoundInvocation.identifier x)
    let (v,.semi :: .word "return" :: more) ← scalar ts | none
    let (w,rest) ← scalar more
    return (.set x v w,rest)
  | _ => none

def item : Reader Item
  | .word "new" :: .word "Object" :: .lp :: ts
  | .word "Object" :: .lp :: ts => do
    let (v,.rp :: rest) ← scalar ts | none
    guard (!v.value.nullish)
    return (.boxed v,rest)
  | .lc :: .rc :: ts => some (.plain,ts)
  | .lc :: .word "toString" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (m,tail) ← stringMethod ts
    match tail with
    | .rc :: .rc :: rest | .semi :: .rc :: .rc :: rest => return (.custom m,rest)
    | _ => none
  | ts => do
    let (v,rest) ← scalar ts
    return (.primitive v,rest)

def atom (ts : Input) : Option (Atom × Input) := do
  if let some (v,rest) := item ts then return (.constant v,rest)
  let .word x :: rest := ts | none
  guard (BoundInvocation.identifier x)
  return (.name x,rest)

def tailTerms : Nat → Reader (List Atom)
  | 0,_ => none
  | n+1,.plus :: rest => do
    let (a,next) ← atom rest
    let (xs,tail) ← tailTerms n next
    return (a::xs,tail)
  | _,ts => some ([],ts)

def arguments : Nat → Reader (List Argument)
  | _,.rp :: rest => some ([],rest)
  | 0,_ => none
  | n+1,ts => do
    let (a,more) ← atom ts
    let (xs,tail) ← tailTerms 16 more
    match tail with
    | .rp :: rest => return ([⟨a,xs⟩],rest)
    | .comma :: rest =>
      let (args,ys) ← arguments n rest
      return (⟨a,xs⟩::args,ys)
    | _ => none

def declaration : Reader (String × Item)
  | .word "var" :: .word name :: .eq :: ts => do
    let (i,rest) ← item ts
    match rest with
    | .semi :: more => return ((name,i),more)
    | .word "try" :: _ =>
      let .custom _ := i | none
      return ((name,i),rest)
    | _ => none
  | _ => none

def definitions : Nat → Reader Environment
  | 0,_ => none
  | n+1,ts => do
    if let some (binding,rest) := declaration ts then
      let (xs,more) ← definitions n rest
      return (binding::xs,more)
    return ([],ts)

def mode : Reader Form
  | .word "Function" :: .lp :: ts => some (.call,ts)
  | .word "new" :: .word "Function" :: .lp :: ts => some (.construct,ts)
  | _ => none

def build : Reader (String × Builder)
  | .word "var" :: .word name :: .eq :: ts => do
    let (kind,more) ← mode ts
    let (args,.semi :: rest) ← arguments 32 more | none
    return ((name,⟨kind,args⟩),rest)
  | _ => none

def declarationLine : Tokens → Bool
  | ⟨.rc,_⟩ :: ⟨.word "try",false⟩ :: _ => false
  | _ :: ts => declarationLine ts
  | [] => true

def gaps (ts : Tokens) :=
  BoundInvocation.safeReturn ts && FunctionGate.safeThrow ts && declarationLine ts

theorem missing_asi (line : Bool) (ts : Tokens) :
    declarationLine (⟨.rc,line⟩ :: ⟨.word "try",false⟩ :: ts) = false := rfl

end JsProof.Test262.DynamicFunction
