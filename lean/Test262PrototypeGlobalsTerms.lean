import Test262PrototypeGlobalsRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeGlobals
open BoundInvocation (Reader Input)

def rootName (s : String) := s == "Object" || s == "Function"

def fields : Nat → Reader (List String)
  | n+1,.dot :: .word s :: ts => do
    let (rest,tail) ← fields n ts
    return (s::rest,tail)
  | _,ts => some ([],ts)

def path : Reader Path
  | .word x :: ts => do
    guard (rootName x || BoundInvocation.identifier x)
    let (ks,tail) ← fields ts.length ts
    return (⟨x,ks⟩,tail)
  | _ => none

def operand : Reader Atom
  | .word "void" :: .number _ :: xs => some (.scalar .undef,xs)
  | ts => do
    if let some (d,tail) := BoundInvocation.scalar ts then
      return (.scalar d,tail)
    let (p,tail) ← path ts
    return (.path p,tail)

def arguments : Nat → Reader (List Atom)
  | _,.rp :: rest => some ([],rest)
  | n+1,ts => do
    let (v,tail) ← operand ts
    match tail with
    | .rp :: rest => return ([v],rest)
    | .comma :: more =>
      let (args,rest) ← arguments n more
      return (v::args,rest)
    | _ => none
  | _,_ => none

def expression : Reader Expression
  | .word "typeof" :: ts => do
    let (v,tail) ← operand ts
    return (.typeOf v,tail)
  | .str k :: .word "in" :: ts => do
    let (p,tail) ← path ts
    return (.member p k,tail)
  | .word "Object" :: .dot :: .word "getOwnPropertyDescriptor" :: .lp :: ts => do
    let (p,.comma :: .str k :: .rp :: rest) ← path ts | none
    return (.snapshot p k,rest)
  | .word "Object" :: .dot :: .word "isExtensible" :: .lp :: ts => do
    let (p,.rp :: rest) ← path ts | none
    return (.extensible p,rest)
  | .word "Object" :: .dot :: .word "preventExtensions" :: .lp :: ts => do
    let (p,.rp :: rest) ← path ts | none
    return (.prevent p,rest)
  | ts => do
    let (a,rest) ← operand ts
    if let (.path p,.lp :: more) := (a,rest) then
      let (args,tail) ← arguments more.length more
      return (.call p args,tail)
    return (.atom a,rest)

def finish : Input → Option Input
  | .comma :: .str _ :: .rp :: .semi :: rest | .rp :: .semi :: rest => some rest
  | _ => none

def assertion : Reader Statement
  | .lp :: ts => do
    let (e,tail) ← expression ts
    return (.expect false e (.atom (.scalar (.flag true))),← finish tail)
  | .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (.call p args,.semi :: .rc :: tail) ← expression ts | none
    return (.raises p args,← finish tail)
  | .dot :: .word op :: .lp :: ts => do
    guard (op == "sameValue" || op == "notSameValue")
    let (lhs,.comma :: more) ← expression ts | none
    let (rhs,tail) ← expression more
    return (.expect (op == "notSameValue") lhs rhs,← finish tail)
  | _ => none

end JsProof.Test262.PrototypeGlobals
