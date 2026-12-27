import Test262DescriptorRead

/-! A single ordinary function called once with primitive arguments.
A Script can be an immediate call or a declaration followed by the call.
No nested execution may update a mapped parameter behind the caller's
back. Each statement has at most one write to a mapped index or binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.ArgumentScripts
open DescriptorScripts

structure Program where
  params : List String
  args : List Scalar
  body : List Statement
  deriving Repr, Lean.ToExpr

-- A dot name cannot be an integer index. A setter may record a value
-- through its receiver. Getters cannot invoke any further accessor.
def safeBody (params : List String) : Body → Bool
  | .constant _ | .arrowConstant _ | .empty | .observe "this" _ | .store "this" _ => true
  | .increment x => !params.contains x
  | _ => false

def simple (params : List String) : DescriptorScripts.Expr → Bool
  | .scalar _ | .name _ | .literal | .call _ | .iteratorSymbol | .arrayValues => true
  | .closure b => safeBody params b
  | .typeOf e | .negative e => simple params e
  | .field e _ rhs | .member e rhs | .equal _ e rhs | .logicalAnd e rhs =>
    simple params e && simple params rhs
  | .apply .prototype e _ _ => simple params e
  | .apply .descriptor e key _ | .apply .own e key _ | .apply .enumerable e key _ =>
    simple params e && simple params key
  | _ => false

def permitted (params : List String) : Action → Bool
  | .evaluate (.apply (.define _) (.name "arguments") key attrs) =>
    simple params key && simple params attrs
  | .write (.name "arguments") key value => simple params key && simple params value
  | .delete (.name "arguments") key => simple params key
  | _ => false

-- An arrow retains the outer arguments binding. An ordinary function
-- called by assert.throws has its own binding, so its deletion must use
-- a captured variable and a literal key.
def supports (params : List String) : Statement → Bool
  | .declare id (some e) => !params.contains id && simple params e
  | .assign id rhs => params.contains id && simple params rhs
  | .act a | .caught true a | .invocation false true _ a => permitted params a
  | .invocation false false _ (.delete (.name id) (.scalar _)) => id != "arguments"
  | .deleteTest (.name "arguments") key _ => simple params key
  | .check e => simple params e
  | .same _ x y => simple params x && simple params y
  | .verify (.name "arguments") key expected false => simple params key && simple params expected
  | .probe _ (.name "arguments") key arg value =>
    simple params key && simple params arg && value.all (simple params)
  | _ => false

def admissible (p : Program) : Bool :=
  p.body.all (supports p.params) && p.body.any (fun s =>
    match s with
    | .check .. | .same .. | .verify .. | .probe .. | .caught true _
    | .deleteTest .. | .invocation .. => true
    | _ => false)

end JsProof.Test262.ArgumentScripts
