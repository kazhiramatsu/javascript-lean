import TestNegativeIterationLex

/-!
A small cover grammar for AssignmentPattern. Each element carries its
necessary conditions into its parent. A comma follows a rest element only
when an explicit token was read. Computed keys and initializer operands are
reads, while shorthand properties without a colon are assignment targets.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.IterationErrors

open Bindings (Tokens Context Site Following)

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

def names (ctx : Context) (xs : List String) : Facts :=
  xs.map fun w => .rule (.name ctx true w)

/-- A bare yield in an operand position may be a YieldExpression in a
    generator. It cannot be diagnosed as a reserved-word reference there. -/
def readName (ctx : Context) (w : Names.Spelled) : Facts :=
  if ctx.generator && w.raw "yield" then []
  else [.rule (.name ctx false w.text)]

private def dropDigits : Tokens → Tokens
  | .digit _ :: more => dropDigits more
  | xs => xs

def atom (ctx : Context) : Tokens → Option (Facts × Tokens)
  | .word w :: rest => some (readName ctx w, rest)
  | .digit _ :: rest => some ([], dropDigits rest)
  | .mark '[' :: .digit _ :: .mark ']' :: rest
  | .mark '[' :: .digit _ :: .mark ',' :: .digit _ :: .mark ',' :: .digit _ :: .mark ']' :: rest
  | .mark '[' :: .mark ']' :: rest | .mark '{' :: .mark '}' :: rest
  | .mark '"' :: rest | .directive :: rest => some ([], rest)
  | _ => none

def initialized (ctx : Context) : Tokens → Option (Bool × Facts × Tokens)
  | .mark '=' :: rest => do
    let (reads, tail) ← atom ctx rest
    return (true, reads, tail)
  | ts => some (false, [], ts)

private def afterComma (close : Char) : Tokens → Option Tokens
  | .word _ :: .mark c :: rest | .dots :: .word _ :: .mark c :: rest
  | .mark c :: rest => if c == close then some rest else none
  | _ => none

private def finish (ctx : Context) (close : Char) (ts : Tokens) :
    Option (Following × Facts × Tokens) := do
  let (init, reads, .mark c :: more) ← initialized ctx ts | none
  if c == close then
    return (if init then .initializer else .closing, reads, more)
  guard (c == ',')
  return (.comma, reads, ← afterComma close more)

private def asBinding : Shape → Tokens → Bindings.Target
  | .pattern, .mark '{' :: _ => .object
  | .pattern, _ => .array
  | _, _ => .identifier

private def element (ctx : Context) (site : Site) (close : Char)
    (read : Tokens → Option (Shape × Facts × Tokens)) (ts : Tokens) :
    Option (Shape × Facts × Tokens) := do
  let (rest, more) := match ts with
    | .dots :: more => (true, more)
    | _ => (false, ts)
  let (shape, facts, tail) ← read more
  let (after, reads, next) ← finish ctx close tail
  let rules := if rest then [Observation.rule (.rest site (asBinding shape more) after)] else []
  return (.pattern, rules ++ .target shape :: facts ++ reads, next)

private def method : Tokens → Option Tokens
  | .word _ :: .mark '(' :: .mark ')' :: .mark '{' :: .mark '}' :: .mark '}' :: rest =>
    some rest
  | .word kw :: .word _ :: .mark '(' :: .mark ')' :: .mark '{' :: .mark '}' :: .mark '}' :: rest =>
    if kw.raw "get" then some rest else none
  | _ => none

/-- An object literal can be the base of a member access. Only the optional
    tail determines the target kind in this case. The setter itself is
    deliberately not treated as a destructuring method. -/
private def optionalBase : Tokens → Option Tokens
  | .word set :: .word _ :: .mark '(' :: .word _ :: .mark ')' :: .mark '{' ::
    .word verb :: .word ctor :: .word _ :: .mark '(' :: .mark '"' :: .mark ')' ::
    .mark ';' :: .mark '}' :: .mark '}' :: .mark '?' :: .word _ :: more =>
      if set.raw "set" && verb.raw "throw" && ctor.raw "new" then some more else none
  | _ => none

private def objectTarget (ctx : Context) (next : Tokens → Option (Shape × Facts × Tokens))
    (ts : Tokens) : Option (Shape × Facts × Tokens) := do
  if let some rest := optionalBase ts then return (.optional, [], rest)
  if let some rest := method ts then return (.pattern, [.target .method], rest)
  let items := match ts with
    | .word _ :: .mark ':' :: more => more
    | _ => ts
  element ctx .object '}' next items

def target : Nat → Context → Tokens → Option (Shape × Facts × Tokens)
  | 0, _, _ => none
  | n + 1, ctx, .mark '[' :: ts => element ctx .array ']' (target n ctx) ts
  | n + 1, ctx, .mark '{' :: ts => objectTarget ctx (target n ctx) ts
  | _ + 1, _, .mark '(' :: .word _ :: .mark ',' :: .word _ :: .mark ')' :: tail =>
    some (.comma, [], tail)
  | _ + 1, _, .mark '(' :: .word w :: .mark ')' :: tail =>
    if w.raw "this" then some (.thisValue, [], tail) else none
  | _ + 1, _, .word _ :: .mark '?' :: .word _ :: tail => some (.optional, [], tail)
  | _ + 1, ctx, .word _ :: .mark '[' :: .word key :: .mark ']' :: tail =>
    some (.member, readName ctx key, tail)
  | _ + 1, _, .word _ :: .mark '(' :: .mark ')' :: tail => some (.call, [], tail)
  | _ + 1, ctx, .word w :: tail =>
    if w.raw "this" then some (.thisValue, [], tail)
    else some (.identifier, names ctx [w.text], tail)
  | _ + 1, _, _ => none

def assignment (ctx : Context) : Tokens → Option Facts
  | .digit _ :: .mark ',' :: ts => do
    let (shape, checks, .mark '=' :: _) ← target 8 ctx ts | none
    return .target shape :: checks
  | _ => none

end JsProof.Test262.Negative.IterationErrors
