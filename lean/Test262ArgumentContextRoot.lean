import Test262ArgumentContextEval

/-! Read mutation of an initially pristine Object.prototype,
creation of an arguments object, and observations after return. The
accessors can read or write a named scalar binding. The anonymous
function has no parameters and does not escape with a live alias. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentContexts
open Objects DescriptorScripts

open Values

structure RootCase where
  bindings : List Statement
  name : Text
  attributes : DescriptorScripts.Expr
  result : String
  values : List Scalar
  observations : List Statement
  deriving Lean.ToExpr, Repr

def exposed (name : Text) : Bool :=
  name == Assignments.ascii "0" || name == Assignments.ascii "length" ||
  name == Assignments.ascii "callee"

def fields (bindings : List String) : DescriptorScripts.Expr → Bool
  | .literal => true
  | .field e _ (.scalar _) => fields bindings e
  | .field e _ (.name id) => bindings.contains id && fields bindings e
  | _ => false

def matchesSlot (p : RootCase) (x : String) (key : Text) : Bool :=
  x == p.result && key == p.name

def RootCase.admits (p : RootCase) : Statement → Bool
  | .verify (.name x) (.scalar (.constant (.text key))) desc false =>
    matchesSlot p x key && fields [] desc
  | .same false (.typeOf (.member (.name x) (.scalar (.constant (.text k))))) (.scalar _) =>
    matchesSlot p x k
  | .same false (.name x) (.scalar _) => x != p.result
  | _ => false

def RootCase.safe (p : RootCase) (strict : Bool) : Bool :=
  (!strict || p.name != Assignments.ascii "callee") &&
  (!p.values.isEmpty || p.name != Assignments.ascii "0") &&
  p.observations.all p.admits &&
  p.observations.any (fun s => match s with | .verify .. => true | _ => false)

namespace Read
open DescriptorScripts.Parser

private def binding (names : List String) : DescriptorScripts.Expr → Bool
  | .scalar _ | .closure (.constant _) => true
  | .closure (.read x) | .closure (.write x) => names.contains x
  | _ => false

private def prepare (names : List String) (rev : List Statement) :
    Nat → Reader (List String × List Statement)
  | _, .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word "Object" ::
    .dot :: .word "prototype" :: .comma :: ts => some ((names,rev.reverse),ts)
  | n+1,ts => do
    let (.declare x (some rhs),more) ← statement ts | none
    guard (!names.contains x && binding names rhs)
    prepare (x::names) (.declare x (some rhs)::rev) n more
  | _,_ => none

private def escape (names : List String) : Reader (String × List Scalar)
  | .word "var" :: .word out :: .gt :: .lp :: .word "function" :: .lp :: .rp :: .lc ::
    .word "return" :: .word "arguments" :: rest => do
    guard (localName out && !names.contains out)
    let tail := match rest with
      | .semi :: more => more
      | _ => rest
    let .rc :: args := tail | none
    let (vs,.semi :: more) ← invocationTail args | none
    return ((out,vs),more)
  | _ => none

def rootCase (ts : Tokens) : Option RootCase := do
  let ((names,bindings),.text k :: .comma :: rest) ← prepare [] [] ts.length ts | none
  guard (exposed k)
  let (attrs,.rp :: .semi :: tail) ← expr rest | none
  guard (fields names attrs)
  let ((out,vs),checks) ← escape names tail
  let tests ← statements checks.length checks
  return ⟨bindings,k,attrs,out,vs,tests⟩

end Read

end JsProof.Test262.ArgumentContexts
