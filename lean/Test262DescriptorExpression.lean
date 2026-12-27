import Test262DescriptorPrimary

/-! Parse a left-associated chain of property accesses. The receiver of a
hasOwnProperty call is retained separately from its argument. Equality
requires three adjacent source tokens and evaluates left to right. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.DescriptorScripts
open Objects Values

namespace Parser

def access (one : Reader Expr) : Reader Expr
  | .dot :: .word key :: xs => some (string (Assignments.ascii key),xs)
  | .lb :: xs => do
    let (k,.rb :: rest) ← one xs | none
    return (k,rest)
  | _ => none

private def suffix (one : Reader Expr) : Nat → Expr → Reader Expr
  | 0, _, _ => none
  | n+1, obj, .dot :: .word op :: .lp :: xs => do
    let test ← match op with
      | "hasOwnProperty" => some Op.own
      | "propertyIsEnumerable" => some Op.enumerable
      | _ => none
    let (k,.rp :: rest) ← one xs | none
    suffix one n (.apply test obj k undef) rest
  | n+1, obj, tail => do
    if let some (k,rest) := access one tail then suffix one n (.member obj k) rest
    else return (obj,tail)

private def simple (one : Reader Expr) (ts : Tokens) : Option (Expr × Tokens) := do
  let (base,tail) ← primary one ts
  suffix one (tail.length+1) base tail

private def unary (one : Reader Expr) : Reader Expr
  | .word "typeof" :: xs => do
    let (v,rest) ← simple one xs
    return (.typeOf v,rest)
  | .bang :: xs => do
    let (v,rest) ← simple one xs
    return (.negative v,rest)
  | xs => simple one xs

private def compareWith (one : Reader Expr) (left : Expr) : Reader Expr
  | .gt :: .gt :: .gt :: xs => do
    let (right,rest) ← unary one xs
    return (.equal false left right,rest)
  | .bang :: .gt :: .gt :: xs => do
    let (right,rest) ← unary one xs
    return (.equal true left right,rest)
  | xs => some (left,xs)

def expression : Nat → Reader Expr
  | 0, _ => none
  | n+1, xs => do
    let (v,tail) ← unary (expression n) xs
    let (first,more) ← compareWith (expression n) v tail
    if let .logical .andOp :: rest := more then
      let (other,tail) ← expression n rest
      return (.logicalAnd first other,tail)
    return (first,more)

def expr (ts : Tokens) : Option (Expr × Tokens) := expression ts.length ts

def action : Reader Action
  | .word "delete" :: xs => do
    let (.member obj key,tail) ← simple expr xs | none
    return (.delete obj key,tail)
  | xs => do
    let (e,tail) ← expr xs
    match e,tail with
    | .member base key, .gt :: right => do
      let (v,rest) ← expr right
      return (.write base key v,rest)
    | .apply .., _ | .call .., _ => return (.evaluate e,tail)
    | _,_ => none

end Parser

end JsProof.Test262.DescriptorScripts
