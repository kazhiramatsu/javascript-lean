import Test262FunctionGateRun
import Test262ForwardReceiverTerms

/-! Script arguments have no user-defined evaluation effects.
The gate tracks the fresh identities of object and Symbol literals.
It also checks that syntax referring to a user function or its
instance cannot resolve to some other binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.FunctionGate
open Objects.FunctionGate (Method)
open BoundInvocation (Input Reader identifier scalar distinct)

structure Bindings where
  user : Option String := none
  created : Option String := none
  dynamic : Option String := none

def Bindings.valid (env : Bindings) :=
  distinct (env.user.toList ++ env.created.toList ++ env.dynamic.toList)

def Bindings.holder (env : Bindings) (x : String) : Option Holder :=
  if x == "JSON" then some .json
  else if env.user == some x then some .user
  else if env.created == some x then some .created
  else none

def method : String → Option Method
  | "call" => some .call
  | "apply" => some .apply
  | "bind" => some .bind
  | _ => none

def literal : Reader Literal
  | .lc :: .rc :: ts => some (.object,ts)
  | .word "NaN" :: ts => some (.scalar (.number .nan),ts)
  | .word "Symbol" :: .lp :: .rp :: ts => some (.symbol,ts)
  | ts => do
    let (v,more) ← scalar ts
    return (.scalar v,more)

def items : Nat → Reader (List Literal)
  | 0,_ => none
  | n+1,ts => do
    let (v,more) ← literal ts
    match more with
    | .rp :: .semi :: rest => return ([v],rest)
    | .comma :: tail =>
      let (vs,rest) ← items n tail
      return (v::vs,rest)
    | _ => none

def args : Reader (List Literal)
  | .rp :: .semi :: ts => some ([],ts)
  | ts => items 32 ts

def operation (env : Bindings) : Reader Site
  | .word "Function" :: .dot :: .word "prototype" :: .dot :: .word m ::
    .dot :: .word "call" :: .lp :: ts => do
    let (target :: vs,more) ← args ts | none
    return (.borrowed (← method m) target vs,more)
  | .word x :: .dot :: .word m :: .lp :: ts => do
    let (vs,more) ← args ts
    return (.direct (← env.holder x) (← method m) vs,more)
  | _ => none

def finalCall : Input → Option Input
  | .rp :: .semi :: ts | .comma :: .str _ :: .rp :: .semi :: ts => some ts
  | _ => none

def assertion (env : Bindings) : Reader Site
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (op,.rc :: after) ← operation env ts | none
    return (op,← finalCall after)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" ::
    .word x :: .dot :: .word m :: .comma :: .str tag :: ts => do
    return (.typeQuery (← env.holder x) (← method m) tag,← finalCall ts)
  | _ => none

def declarations : Reader String
  | .word "function" :: .word x :: .lp :: .rp :: .lc :: .rc :: ts => some (x,ts)
  | _ => none

def allocate (name : String) : Reader String
  | .word "var" :: .word x :: .eq :: .word "new" :: .word y :: .semi :: ts
  | .word "var" :: .word x :: .eq :: .word "new" :: .word y :: .lp :: .rp :: .semi :: ts => do
    guard (name == y)
    return (x,ts)
  | _ => none

def setParent (name : String) (dyn : Option String) : Reader Setup
  | .word x :: .dot :: .word "prototype" :: .eq :: .word "Function" :: .dot ::
    .word "prototype" :: .semi :: ts => do
    guard (x == name && dyn.isNone)
    return (.inheritProto,ts)
  | .word x :: .dot :: .word "prototype" :: .eq :: .word y :: .semi :: ts => do
    guard (x == name && dyn == some y)
    return (.inheritFunction,ts)
  | _ => none

def copiedMethod (name : String) : Reader Method
  | .word x :: .dot :: .word y :: .eq :: .word "Function" :: .dot :: .word "prototype" ::
    .dot :: .word z :: .semi :: ts => do
    guard (name == x && y == z)
    return (← method y,ts)
  | _ => none

def afterDeclaration (tag : Option String) (ts : Input) :
    Option ((Setup × Bindings) × Input) := do
  let (x,rest) ← declarations ts
  if let some (init,tail) := setParent x tag rest then
    let (y,more) ← allocate x tail
    return ((init,⟨some x,some y,tag⟩),more)
  guard tag.isNone
  if let some (y,more) := allocate x rest then
    let (m,tail) ← copiedMethod y more
    return ((.copy m,⟨some x,some y,none⟩),tail)
  return ((.base,⟨some x,none,none⟩),rest)

def prepare : Reader (Setup × Bindings)
  | .word "var" :: .word tag :: .eq :: .word "Function" :: .lp :: .rp :: .semi :: ts =>
    afterDeclaration (some tag) ts
  | .word "function" :: ts => afterDeclaration none (.word "function" :: ts)
  | .word x :: .dot :: .word "prototype" :: .eq :: .word "Function" :: .dot ::
      .word "prototype" :: .semi :: ts => do
    let (y,rest) ← declarations ts
    guard (x == y)
    let (z,more) ← allocate x rest
    return ((.inheritProto,⟨some x,some z,none⟩),more)
  | ts => some ((.base,{}),ts)

end JsProof.Test262.FunctionGate
