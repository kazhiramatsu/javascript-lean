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
  | .bor => 5
  | .bxor => 6
  | .band => 7
  | .eq | .ne | .loose _ => 8
  | .lt | .le | .gt | .ge => 9
  | .shl | .shr | .ushr => 10
  | .add | .sub => 11
  | .mul | .div | .rem => 12
  | .exp => 13

private def target : Expr → Bool
  | .ident _ | .get .. | .index .. | .superGet .. | .privateGet .. | .fixed _ => true
  | _ => false

-- The callback consumes one level of expression nesting. Each separate
-- list or suffix loop consumes at least one token per recursive step.
private abbrev Parse := Nat → Read Part

/-- AssignmentExpression occurs in arguments, initializers, elements,
computed names and both conditional arms. Only an Expression consumes
the comma operator. Build a left-associated chain without changing
the precedence parser's handling of arrows and assignments. -/
private def commaTail (one : Read Expr) : Nat → Expr → Read Expr
  | 0, _, ts => failAt ts "comma expression limit"
  | n+1, left, ⟨.comma,_,_⟩ :: rest => do
    let (right, tail) ← one rest
    commaTail one n (.comma left right) tail
  | _+1, left, ts => .ok (left, ts)

def fullExpression (one : Read Expr) (ts : Tokens) : Result (Expr × Tokens) := do
  let (first, rest) ← one ts
  match rest with
  | ⟨.comma,_,_⟩ :: _ => commaTail one (rest.length+1) first rest
  | _ => return (first, rest)

private def grouped (parse : Parse) : Read Expr :=
  fullExpression fun ts => do
    let (e, tail) ← parse 1 ts
    return (e.value, tail)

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

/-- Only a comma in element position is an elision. A comma directly
after an expression terminates the element, including before ']'. -/
private def elements (parse : Parse) : Nat → Read (List (Option Expr))
  | 0, ts => failAt ts "array literal limit"
  | _+1, ⟨.rb,_,_⟩ :: rest => .ok ([], rest)
  | n+1, ⟨.comma,_,_⟩ :: rest => do
    let (tail, more) ← elements parse n rest
    return (none :: tail, more)
  | n+1, ts => do
    let (item, tail) ← parse 1 ts
    match tail with
    | ⟨.comma,_,_⟩ :: rest =>
      let (items, more) ← elements parse n rest
      return (some item.value :: items, more)
    | ⟨.rb,_,_⟩ :: rest => return ([some item.value], rest)
    | _ => failAt tail "expected ',' or ']' in array literal"

private def property (ts : Tokens) : Result (Key × Tokens) := do
  let t :: rest := ts | failAt ts "expected a data property name"
  let k ← match t.kind with
    | .word name => pure (key name)
    | .str s => pure (.string s)
    | .numeric n => do
      let some k := n.property | failAt ts "numeric property name cannot be rendered"
      pure k
    | _ => failAt ts "expected an explicit data property name"
  return (k, rest)

def bindingName : Read String
  | ⟨.word x,_,_⟩ :: ts => .ok (x, ts)
  | ts => failAt ts "expected a binding identifier"

def parameters : Nat → Read (List String)
  | 0, ts => failAt ts "parameter list limit"
  | _+1, ⟨.rp,_,_⟩ :: rest => .ok ([], rest)
  | n+1, ts => do
    let (x, rest) ← bindingName ts
    match rest with
    | ⟨.comma,_,_⟩ :: tail =>
      let (xs, more) ← parameters n tail
      return (x :: xs, more)
    | ⟨.rp,_,_⟩ :: tail => return ([x], tail)
    | _ => failAt rest "expected ',' or ')' in parameters"

private def functionExpression (block : Read (List Stmt)) (budget : Nat) : Read Expr := fun ts => do
  let (inner, rest) := match ts with
    | ⟨.word x,_,_⟩ :: tail => (some x, tail)
    | _ => (none, ts)
  let (params, rest) ← parameters budget (← expect .lp "expected '(' after function" rest)
  let (body, tail) ← block (← expect .lc "expected a function body" rest)
  let display := (bytes (inner.getD "")).map Char.toNat
  return (.function inner params body (some display), tail)

private def methodDefinition (block : Read (List Stmt)) (budget : Nat) (kind : MethodKind)
    (ts : Tokens) : Result (Expr × Tokens) := do
  let rest ← expect .lp "expected '(' in method definition" ts
  let (params, more) ← match kind with
    | .plain => parameters budget rest
    | .getter => do
      let tail ← expect .rp "getter takes no parameters" rest
      pure ([], tail)
    | .setter => do
      let (x, tail) ← bindingName rest
      let after ← expect .rp "setter requires one parameter" tail
      pure ([x], after)
  let (body, tail) ← block (← expect .lc "expected method body" more)
  return (.method kind params body, tail)

/-- A property literally named get or set can still be a method, a
data field or shorthand. Look ahead for a separate property name. -/
private def accessorHead : Tokens → Option (MethodKind × Tokens)
  | ⟨.word x,_,_⟩ :: t :: tail =>
    match t.kind with
    | .word _ | .privateId _ | .str _ | .numeric _ | .lb =>
      if x = "get" then some (.getter, t :: tail)
      else if x = "set" then some (.setter, t :: tail) else none
    | _ => none
  | _ => none

private def computedName (parse : Parse) (ts : Tokens) : Result (Expr × Tokens) := do
  let (k, rest) ← parse 1 ts
  return (k.value, ← expect .rb "expected ']' after computed name" rest)

private def propertyName (parse : Parse) : Read Expr
  | ⟨.lb,_,_⟩ :: more => computedName parse more
  | ts => do
    let (k, rest) ← property ts
    return (.lit (keyValue k), rest)

private abbrev ClassBody := Option (List String × List Stmt) × List (Bool × Expr × Expr)

private def classFieldEnd : Tokens → Result Tokens
  | ⟨.semi,_,_⟩ :: rest => .ok rest
  | ts@(⟨.rc,_,_⟩ :: _) => .ok ts
  | ts@(⟨_,_,true⟩ :: _) => .ok ts
  | ts => failAt ts "expected a class field terminator"

/-- Staticness is determined before method or field parsing. A method
named static, or an initialized field of that name, has no modifier. -/
private def staticHead : Tokens → Bool × Tokens
  | ts@(⟨.word "static",_,_⟩ :: t :: rest) =>
    match t.kind with
    | .word _ | .privateId _ | .str _ | .numeric _ | .lb => (true,t :: rest)
    | _ => (false,ts)
  | ts => (false,ts)

private def classBody (block : Read (List Stmt)) (parse : Parse) : Nat → Read ClassBody
  | 0, ts => failAt ts "class element limit"
  | _+1, ⟨.rc,_,_⟩ :: rest => .ok ((none,[]),rest)
  | n+1, ⟨.semi,_,_⟩ :: rest => classBody block parse n rest
  | n+1, ⟨.word "static",_,_⟩ :: ⟨.lc,_,_⟩ :: tail => do
    let (body,rest) ← block tail
    let ((ctor,items),more) ← classBody block parse n rest
    return ((ctor,(true,.lit .undef,.staticBlock body)::items),more)
  | n+1, ts => do
    let (isStatic,head) := staticHead ts
    let (kind,start) := (accessorHead head).getD (.plain,head)
    let computed := match start with | ⟨.lb,_,_⟩ :: _ => true | _ => false
    let (name,rest) ← match start with
      | ⟨.privateId x,_,_⟩ :: tail => pure (Expr.privateName x,tail)
      | _ => propertyName parse start
    let fixedName := match name with
      | .lit v => if computed then none else some v
      | _ => none
    let ctor := !isStatic && fixedName == some (keyValue (key "constructor"))
    if isStatic && fixedName == some (keyValue (key "prototype")) then
      failAt ts "static class member named prototype"
    if kind != .plain && ctor then failAt ts "constructor cannot be an accessor"
    if let ⟨.lp,_,_⟩ :: _ := rest then
      let (method,tail) ← methodDefinition block (n+1) kind rest
      let ((found,items),more) ← classBody block parse n tail
      if ctor then
        if found.isSome then failAt ts "duplicate class constructor"
        let .method .plain ps stmts := method | failAt ts "invalid constructor"
        return ((some (ps,stmts),items),more)
      return ((found,(isStatic,name,method)::items),more)
    if kind != .plain then failAt rest "expected accessor parameters"
    if fixedName == some (keyValue (key "constructor")) then failAt ts "field named constructor"
    let (value,tail) ← match rest with
      | ⟨.eq,_,_⟩ :: after => do
        let (value,tail) ← parse 1 after
        pure (value.value,tail)
      | _ => pure (Expr.lit .undef,rest)
    let ((found,items),more) ← classBody block parse n (← classFieldEnd tail)
    return ((found,(isStatic,name,value)::items),more)

private def classExpression (block : Read (List Stmt)) (parse : Parse)
    (budget : Nat) : Read Expr := fun ts => do
  let (inner,rest) := match ts with
    | ⟨.word "extends",_,_⟩ :: _ => (none,ts)
    | ⟨.word name,_,_⟩ :: tail => (some name,tail)
    | _ => (none,ts)
  let (parent,tail) ← match rest with
    | ⟨.word "extends",_,_⟩ :: more => do
      match more with
      | ⟨.word "void",_,_⟩ :: _ | ⟨.word "typeof",_,_⟩ :: _ | ⟨.word "delete",_,_⟩ :: _
      | ⟨.bang,_,_⟩ :: _ | ⟨.tilde,_,_⟩ :: _ | ⟨.op .sub,_,_⟩ :: _ | ⟨.op .add,_,_⟩ :: _ | ⟨.update _,_,_⟩ :: _ =>
        failAt more "expected left-hand side expression after extends"
      | _ =>
        let (p,tail) ← parse 16 more
        pure (some p.value,tail)
    | _ => pure (none,rest)
  let ((ctor,members),more) ← classBody block parse budget (← expect .lc "expected class body" tail)
  let display := (bytes (inner.getD "")).map Char.toNat
  return (.classDef inner parent ctor members (some display),more)

-- The grammar distinguishes proto setters from shorthand and computed
-- data properties even when all three spell the same key at runtime.
private def field (block : Read (List Stmt)) (parse : Parse) (budget : Nat) (ts : Tokens) :
    Result ((Option Expr × Expr) × Tokens) := do
  if let some (kind, more) := accessorHead ts then
    let (k, rest) ← propertyName parse more
    let (v, tail) ← methodDefinition block budget kind rest
    return ((some k, v), tail)
  if let ⟨.lb,_,_⟩ :: more := ts then
    let (k, tail) ← computedName parse more
    if let ⟨.lp,_,_⟩ :: _ := tail then
      let (v, left) ← methodDefinition block budget .plain tail
      return ((some k, v), left)
    let (v, left) ← parse 1 (← expect .colon "expected ':' after computed name" tail)
    return ((some k, v.value.named none), left)
  let (k, rest) ← property ts
  if let ⟨.lp,_,_⟩ :: _ := rest then
    let (v, left) ← methodDefinition block budget .plain rest
    return ((some (.lit (keyValue k)), v), left)
  if let ⟨.colon,_,_⟩ :: more := rest then
    let (v, tail) ← parse 1 more
    let name := if k = key "__proto__" then none else some (Expr.lit (keyValue k))
    let hint := match name, k with
      | some _, .string units => some units
      | _, _ => some []
    return ((name, v.value.named hint), tail)
  let ⟨.word x,_,_⟩ :: _ := ts | failAt rest "missing property value"
  if !identifier x then failAt ts "invalid shorthand identifier"
  return ((some (.lit (keyValue k)), .ident x), rest)

private def fields (block : Read (List Stmt)) (parse : Parse) (hasProto : Bool) :
    Nat → Read (List (Option Expr × Expr))
  | 0, ts => failAt ts "property list limit"
  | _+1, ⟨.rc,_,_⟩ :: rest => .ok ([], rest)
  | n+1, ts => do
    let (entry, tail) ← field block parse (n+1) ts
    if hasProto && entry.1.isNone then failAt ts "duplicate literal prototype setter"
    match tail with
    | ⟨.comma,_,_⟩ :: more =>
      let (xs, left) ← fields block parse (hasProto || entry.1.isNone) n more
      return (entry :: xs, left)
    | ⟨.rc,_,_⟩ :: more => return ([entry], more)
    | _ => failAt tail "expected ',' or '}' in object literal"

private def unary (parse : Parse) (op : Unary) (ts : Tokens) : Result (Expr × Tokens) := do
  let (arg, rest) ← parse 14 ts
  return (.unary op arg.value, rest)

private def atom (block : Read (List Stmt)) (parse : Parse) (budget : Nat) (ts : Tokens) : Result (Expr × Tokens) := do
  let t :: rest := ts | failAt ts "expected an expression"
  match t.kind with
  | .numeric n => return (.lit n.value, rest)
  | .str s => return (.lit (text s), rest)
  | .word "true" => return (.lit (flag true), rest)
  | .word "false" => return (.lit (flag false), rest)
  | .word "null" => return (.lit (.primitive .null), rest)
  | .word "this" => return (.self, rest)
  | .word "function" => functionExpression block budget rest
  | .word "class" => classExpression block parse budget rest
  | .word "super" =>
    match rest with
    | ⟨.lp,_,_⟩ :: tail =>
      let (args,more) ← arguments parse budget tail
      return (.superCall args,more)
    | ⟨.dot,_,_⟩ :: ⟨.word name,_,_⟩ :: more =>
      return (.superGet (.lit (keyValue (key name))),more)
    | ⟨.lb,_,_⟩ :: tail =>
      let (field,after) ← grouped parse tail
      let more ← expect .rb "expected ']' after super property expression" after
      return (.superGet field,more)
    | _ => failAt rest "expected a super property"
  | .word "new" =>
    match rest with
    | ⟨.dot,_,_⟩ :: ⟨.word "target",_,_⟩ :: more => return (.newTarget,more)
    | ⟨.word "void",_,_⟩ :: _ | ⟨.word "typeof",_,_⟩ :: _ | ⟨.word "delete",_,_⟩ :: _
    | ⟨.bang,_,_⟩ :: _ | ⟨.tilde,_,_⟩ :: _ | ⟨.op .sub,_,_⟩ :: _ | ⟨.op .add,_,_⟩ :: _ | ⟨.update _,_,_⟩ :: _ =>
      failAt rest "expected a constructor expression"
    | _ =>
      -- Floor 15 includes computed and dotted names, leaving this new's
      -- arguments outside its operand. A grouped call can still be a target.
      let (ctor, tail) ← parse 15 rest
      match tail with
      | ⟨.lp,_,_⟩ :: after =>
        let (args, more) ← arguments parse budget after
        return (.construction ctor.value args,more)
      | _ => return (.construction ctor.value [],tail)
  | .word "void" => unary parse .voidOp rest
  | .word "delete" =>
    let (arg, tail) ← parse 14 rest
    if arg.value.privateTarget then failAt ts "private references cannot be deleted"
    match arg.value with
    | .ident _ =>
      failAt ts "cannot delete an unqualified name in a module"
    | _ => return (.delete arg.value, tail)
  | .word "typeof" =>
    let (arg, tail) ← parse 14 rest
    return (.typeOf arg.value, tail)
  | .update increment =>
    let (operand, tail) ← parse 14 rest
    if !target operand.value then failAt ts "invalid update target"
    return (.update increment false operand.value, tail)
  | .op .sub => unary parse .neg rest
  | .op .add => unary parse .pos rest
  | .bang => unary parse .not rest
  | .tilde => unary parse .complement rest
  | .word name =>
    if identifier name then return (.ident name, rest)
    failAt ts "invalid expression identifier"
  | .lp =>
    let (inner, tail) ← grouped parse rest
    return (inner, ← expect .rp "expected ')' after expression" tail)
  | .lb =>
    let (xs, tail) ← elements parse budget rest
    return (.array xs, tail)
  | .lc =>
    let (xs, tail) ← fields block parse false budget rest
    return (.record xs, tail)
  | _ => failAt ts "expected an expression"

/-- Parentheses preserve assignment references but the grouped left
side does not satisfy IsIdentifierRef for function name inference. -/
private def inferLocal (direct : Bool) (left right : Expr) : Expr :=
  match direct, left with
  | true, .ident x => right.namedLocal x
  | _, _ => right

private def chainName (guarded : Bool) : Read ChainLink
  | ⟨.word name,_,_⟩ :: tail => .ok (.get guarded (key name), tail)
  | ⟨.privateId name,_,_⟩ :: tail => .ok (.privateGet guarded name, tail)
  | ts => failAt ts "expected a property name"

private def chainLink (parse : Parse) (budget : Nat) (guarded : Bool) : Read ChainLink
  | ⟨.lb,_,_⟩ :: rest => do
    let (e, tail) ← grouped parse rest
    return (.index guarded e, ← expect .rb "expected ']' after property expression" tail)
  | ⟨.lp,_,_⟩ :: rest => do
    let (args, tail) ← arguments parse budget rest
    return (.call guarded args, tail)
  | ts => chainName guarded ts

/-- A continuous chain includes ordinary accesses and calls that
follow its first optional link. Grouping returns to the outer parser. -/
private def chainTail (parse : Parse) : Nat → List ChainLink → Read (List ChainLink)
  | 0, _, ts => failAt ts "optional chain limit"
  | n+1, acc, ts => do
    let (link, tail) ← match ts with
      | ⟨.optional,_,_⟩ :: rest => chainLink parse n true rest
      | ⟨.dot,_,_⟩ :: rest => chainName false rest
      | ⟨.lb,_,_⟩ :: _ | ⟨.lp,_,_⟩ :: _ => chainLink parse n false ts
      | _ => return (acc.reverse, ts)
    chainTail parse n (link :: acc) tail

private def more (parse : Parse) (floor : Nat) (direct : Bool) : Nat → Part → Read Part
  | 0, _, ts => failAt ts "expression limit"
  | _+1, left, [] => .ok (left, [])
  | n+1, left, t :: ts => do
    match t.kind with
    | .optional =>
      if floor = 15 then failAt (t :: ts) "parenthesize an optional constructor"
      let (links, rest) ← chainTail parse n [] (t :: ts)
      more parse floor false n ⟨.chain left.value links, none⟩ rest
    | .dot =>
      match ts with
      | ⟨.word name,_,_⟩ :: rest =>
        let member := match left.value, name with
          | .ident baseName, memberName =>
            match Fixed.read baseName (key memberName) with
            | some w => Expr.fixed w
            | none => .get left.value (key name)
          | _, _ => .get left.value (key name)
        more parse floor false n ⟨member, none⟩ rest
      | ⟨.privateId name,_,_⟩ :: rest =>
        more parse floor false n ⟨.privateGet left.value name, none⟩ rest
      | _ => failAt ts "expected a property name after '.'"
    | .lb =>
      let (field, tail) ← grouped parse ts
      let rest ← expect .rb "expected ']' after property expression" tail
      let member := match left.value, field with
        | .ident baseName, .lit (.primitive (.text s)) =>
          match Fixed.read baseName (.string s) with
          | some w => Expr.fixed w
          | none => .index left.value field
        | _, _ => .index left.value field
      more parse floor false n ⟨member, none⟩ rest
    | .lp =>
      if floor = 15 then return (left, t :: ts)
      let (args, tail) ← arguments parse n ts
      more parse floor false n ⟨Expr.application left.value args, none⟩ tail
    | .word "instanceof" =>
      if 9 < floor then return (left, t :: ts)
      let (right, rest) ← parse 10 ts
      more parse floor false n ⟨.instanceOf left.value right.value, none⟩ rest
    | .word "in" =>
      if 9 < floor then return (left, t :: ts)
      let (right, rest) ← parse 10 ts
      more parse floor false n ⟨.hasKey left.value right.value, none⟩ rest
    | .op op =>
      let power := precedence op
      if power < floor then return (left, t :: ts)
      -- The right operand of ** is itself an ExponentiationExpression.
      let (right, rest) ← parse (if op = .exp then power else power+1) ts
      let tag := family op
      if conflicts tag left.nullish || conflicts tag right.nullish then
        failAt (t :: ts) "parenthesize a mix of '??' and '&&' or '||'"
      more parse floor false n ⟨.binary op left.value right.value, tag⟩ rest
    | .question =>
      if 2 < floor then return (left, t :: ts)
      let (yes, tail) ← parse 1 ts
      let (no, rest) ← parse 1 (← expect .colon "expected ':' in conditional" tail)
      return (⟨.choose left.value yes.value no.value, none⟩, rest)
    | .update increment =>
      if floor ≥ 15 || t.line then return (left, t :: ts)
      if !target left.value then failAt (t :: ts) "invalid update target"
      let out := Part.mk (.update increment true left.value) none
      match ts with
      | ⟨.dot,_,_⟩ :: _ | ⟨.lp,_,_⟩ :: _ | ⟨.lb,_,_⟩ :: _
      | ⟨.optional,_,_⟩ :: _ => return (out, ts)
      | _ => more parse floor false n out ts
    | .modify op =>
      if 1 < floor then return (left, t :: ts)
      if !target left.value then failAt (t :: ts) "invalid assignment target"
      let (right, rest) ← parse 1 ts
      let value := if (family op).isSome then inferLocal direct left.value right.value else right.value
      return (⟨.modify op left.value value, none⟩, rest)
    | .eq =>
      if 1 < floor then return (left, t :: ts)
      if !target left.value then failAt (t :: ts) "invalid assignment target"
      let (right, rest) ← parse 1 ts
      return (⟨.assign left.value (inferLocal direct left.value right.value), none⟩, rest)
    | _ => return (left, t :: ts)

/-- Look ahead through a simple parameter list only when the closing
parenthesis is immediately followed by => without a line terminator. A
failed lookahead leaves the ordinary parenthesized expression untouched. -/
private def arrowParameters : Nat → Tokens → Option (List String × Tokens)
  | 0, _ => none
  | _+1, ⟨.rp,_,_⟩ :: ⟨.arrow,_,false⟩ :: ts => some ([],ts)
  | _+1, ⟨.word x,_,_⟩ :: ⟨.rp,_,_⟩ :: ⟨.arrow,_,false⟩ :: ts => some ([x],ts)
  | n+1, ⟨.word x,_,_⟩ :: ⟨.comma,_,_⟩ :: ts =>
    (arrowParameters n ts).map fun p => (x :: p.1,p.2)
  | _+1, _ => none

private def arrowHead (budget : Nat) : Tokens → Option (List String × Tokens)
  | ⟨.word x,_,_⟩ :: ⟨.arrow,_,false⟩ :: ts => some ([x],ts)
  | ⟨.lp,_,_⟩ :: ts => arrowParameters budget ts
  | _ => none

private def concise (block : Read (List Stmt)) (parse : Parse) : Read (List Stmt)
  | ⟨.lc,_,_⟩ :: rest => block rest
  | ts => do
    let (e, tail) ← parse 1 ts
    return ([.ret e.value], tail)

-- Exponentiation accepts an UpdateExpression on the left. Grouping
-- admits a unary expression by making it a PrimaryExpression.
private def unaryStart : Tokens → Bool
  | ⟨.bang,_,_⟩ :: _ | ⟨.tilde,_,_⟩ :: _ | ⟨.op .sub,_,_⟩ :: _ | ⟨.op .add,_,_⟩ :: _
  | ⟨.word "void",_,_⟩ :: _ | ⟨.word "typeof",_,_⟩ :: _ | ⟨.word "delete",_,_⟩ :: _ => true
  | _ => false

private def climb (block : Read (List Stmt)) : Nat → Parse
  | 0, _, ts => failAt ts "expression nesting limit"
  | n+1, floor, ts => do
    if floor = 1 then
      if let some (params, rest) := arrowHead (n+1) ts then
        let (body, tail) ← concise block (climb block n) rest
        return (⟨.arrow params body (some []), none⟩, tail)
    if floor ≤ 9 then
      if let ⟨.privateId name,_,_⟩ :: ⟨.word "in",_,_⟩ :: tail := ts then
        let (right,rest) ← climb block n 10 tail
        return ← more (climb block n) floor false (n+1) ⟨.privateIn name right.value,none⟩ rest
    let (first, rest) ← atom block (climb block n) (n+1) ts
    if let ⟨.op .exp,_,_⟩ :: _ := rest then
      if unaryStart ts then failAt rest "parenthesize a unary expression before '**'"
    let direct := match ts with
      | ⟨.word _,_,_⟩ :: _ => true
      | _ => false
    more (climb block n) floor direct (n+1) ⟨first, none⟩ rest

def classDeclaration (block : Read (List Stmt)) (budget : Nat) : Read Stmt := fun ts => do
  let (definition,more) ← classExpression block (climb block budget) budget ts
  let .classDef (some name) .. := definition | failAt ts "class declaration requires a name"
  return (.declare true name definition,more)

def expression (block : Read (List Stmt)) (budget : Nat) (ts : Tokens) : Result (Expr × Tokens) := do
  let (e, tail) ← climb block budget 1 ts
  return (e.value, tail)

end JsProof.Flow.Reader
