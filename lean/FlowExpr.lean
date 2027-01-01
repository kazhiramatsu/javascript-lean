import FlowLex

/-! Precedence climbing for AssignmentExpression. Parentheses reset the
short-circuit family without changing the reference used by a call. -/
set_option backward.match.sparseCases false
namespace JsProof.Flow.Reader

private structure Part where
  value : Expr
  nullish : Option Bool := none

private def family : Binary → Option Bool
  | .coalesce => some true
  | .andOp | .orOp => some false
  | _ => none

private def conflicts : Option Bool → Option Bool → Bool
  | some a, some b => a != b
  | _, _ => false

private def precedence : Binary → Nat
  | .orOp | .coalesce => 3
  | .andOp => 4
  | .eq | .ne => 5
  | .lt | .le | .gt | .ge => 6
  | .add | .sub => 7
  | .mul | .div | .rem => 8

private def target : Expr → Bool
  | .ident _ | .get .. | .index .. => true
  | _ => false

-- The callback consumes one level of expression nesting. Each separate
-- list or suffix loop consumes at least one token per recursive step.
private abbrev Parse := Nat → Read Part

private def arguments (parse : Parse) : Nat → Read (List Expr)
  | 0, ts => failAt ts "argument list limit"
  | _+1, ⟨.rp,_,_⟩ :: rest => .ok ([], rest)
  | n+1, ts => do
    let (arg, tail) ← parse 1 ts
    match tail with
    | ⟨.comma,_,_⟩ :: rest =>
      let (args, more) ← arguments parse n rest
      return (arg.value :: args, more)
    | ⟨.rp,_,_⟩ :: rest => return ([arg.value], rest)
    | _ => failAt tail "expected ',' or ')' in call"

private def property (ts : Tokens) : Result (Key × Tokens) := do
  let t :: rest := ts | failAt ts "expected a data property name"
  let k ← match t.kind with
    | .word name => pure (key name)
    | .str s => pure (.string s)
    | .decimal n =>
      if n ≤ 9007199254740991 then pure (key (toString n))
      else failAt ts "numeric property key outside the safe integer range"
    | .bigint n => pure (key (toString n))
    | _ => failAt ts "expected an explicit data property name"
  if k = key "__proto__" then failAt ts "prototype setters are unsupported"
  return (k, rest)

private def fields (parse : Parse) : Nat → Read (List (Key × Expr))
  | 0, ts => failAt ts "property list limit"
  | _+1, ⟨.rc,_,_⟩ :: rest => .ok ([], rest)
  | n+1, ts => do
    let (k, rest) ← property ts
    let (v, tail) ← parse 1 (← expect .colon "expected ':' after property name" rest)
    match tail with
    | ⟨.comma,_,_⟩ :: more =>
      let (xs, left) ← fields parse n more
      return ((k, v.value) :: xs, left)
    | ⟨.rc,_,_⟩ :: more => return ([(k, v.value)], more)
    | _ => failAt tail "expected ',' or '}' in object literal"

private def unary (parse : Parse) (op : Unary) (ts : Tokens) : Result (Expr × Tokens) := do
  let (arg, rest) ← parse 9 ts
  return (.unary op arg.value, rest)

private def atom (parse : Parse) (budget : Nat) (ts : Tokens) : Result (Expr × Tokens) := do
  let t :: rest := ts | failAt ts "expected an expression"
  match t.kind with
  | .decimal n => return (.lit (num n), rest)
  | .bigint n => return (.lit (big (.ofNat n)), rest)
  | .str s => return (.lit (text s), rest)
  | .word "true" => return (.lit (flag true), rest)
  | .word "false" => return (.lit (flag false), rest)
  | .word "null" => return (.lit (.primitive .null), rest)
  | .word "undefined" => return (.lit .undef, rest)
  | .word "this" => return (.self, rest)
  | .word "void" => unary parse .voidOp rest
  | .word "typeof" =>
    let (arg, tail) ← parse 9 rest
    return (.typeOf arg.value, tail)
  | .op .sub => unary parse .neg rest
  | .bang => unary parse .not rest
  | .word name =>
    if identifier name then return (.ident name, rest)
    failAt ts "invalid expression identifier"
  | .lp =>
    let (inner, tail) ← parse 1 rest
    return (inner.value, ← expect .rp "expected ')' after expression" tail)
  | .lc =>
    let (xs, tail) ← fields parse budget rest
    return (.record xs, tail)
  | _ => failAt ts "expected an expression"

private def more (parse : Parse) (floor : Nat) : Nat → Part → Read Part
  | 0, _, ts => failAt ts "expression limit"
  | _+1, left, [] => .ok (left, [])
  | n+1, left, t :: ts => do
    match t.kind with
    | .dot =>
      let ⟨.word name,_,_⟩ :: rest := ts | failAt ts "expected a property name after '.'"
      more parse floor n ⟨.get left.value (key name), none⟩ rest
    | .lb =>
      let (field, tail) ← parse 1 ts
      let rest ← expect .rb "expected ']' after property expression" tail
      more parse floor n ⟨.index left.value field.value, none⟩ rest
    | .lp =>
      let (args, tail) ← arguments parse n ts
      more parse floor n ⟨.call left.value args, none⟩ tail
    | .op op =>
      let power := precedence op
      if power < floor then return (left, t :: ts)
      let (right, rest) ← parse (power+1) ts
      let tag := family op
      if conflicts tag left.nullish || conflicts tag right.nullish then
        failAt (t :: ts) "parenthesize a mix of '??' and '&&' or '||'"
      more parse floor n ⟨.binary op left.value right.value, tag⟩ rest
    | .question =>
      if 2 < floor then return (left, t :: ts)
      let (yes, tail) ← parse 1 ts
      let (no, rest) ← parse 1 (← expect .colon "expected ':' in conditional" tail)
      return (⟨.choose left.value yes.value no.value, none⟩, rest)
    | .eq =>
      if 1 < floor then return (left, t :: ts)
      if !target left.value then failAt (t :: ts) "invalid assignment target"
      let (right, rest) ← parse 1 ts
      return (⟨.assign left.value right.value, none⟩, rest)
    | _ => return (left, t :: ts)

private def climb : Nat → Parse
  | 0, _, ts => failAt ts "expression nesting limit"
  | n+1, floor, ts => do
    let (first, rest) ← atom (climb n) (n+1) ts
    more (climb n) floor (n+1) ⟨first, none⟩ rest

def expression (budget : Nat) (ts : Tokens) : Result (Expr × Tokens) := do
  let (e, tail) ← climb budget 1 ts
  return (e.value, tail)

end JsProof.Flow.Reader
