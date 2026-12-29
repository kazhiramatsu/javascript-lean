import ObjectSlotProjection
import Test262Descriptor
import Test262Methods
import Test262MethodExtensions

/-! Closed observations of one fresh string key. The ordinary
descriptor machine runs the complete instruction sequence on a
receiver projected to that key. A separate proof transports every
field definition to arbitrary surrounding own properties. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorIntrinsicSlot
open Objects
open Values (Text)
open DescriptorScripts (Statement Scalar undef string)
open Assignments (ascii)

inductive Host where
  | math | json | function
  deriving Lean.ToExpr, Repr

def Host.name : Host → String
  | .math => "Math"
  | .json => "JSON"
  | .function => "Function"

def excluded (owner : Host) (key : Text) : Bool :=
  let extras := match owner with
    | .math => ["E","LN10","LN2","LOG10E","LOG2E","PI","SQRT1_2","SQRT2"]
    | .json => []
    | .function => ["name","length","prototype","caller","arguments"]
  extras.any (fun x => ascii x == key) ||
    (Properties.standard owner.name ++ MethodExtensions.edition26).any fun ⟨path,k,_,_⟩ =>
      path == [owner.name] && ascii k == key

inductive Plan where
  | absent
  | revise (initial : DescriptorScripts.Expr) (prior : Scalar)
      (patch : DescriptorScripts.Expr) (finalValue : Scalar)
  | probe (initial : DescriptorScripts.Expr) (patch : Option DescriptorScripts.Expr)
      (expected : DescriptorScripts.Expr) (cleanup : Bool)
  deriving Lean.ToExpr, Repr

structure Job where
  host : Host
  key : Text
  plan : Plan
  deriving Lean.ToExpr, Repr

abbrev Program := List Job

def decode : DescriptorScripts.Expr → Option Objects.Properties.Fields
  | .literal => some {}
  | .field prev name (.scalar x) => do
    let f ← decode prev
    let v ← DescriptorScripts.scalarValue x
    if name == ascii "value" then
      guard f.value.isNone
      return {f with value := some v}
    let .primitive (.flag b) := v | none
    if name == ascii "writable" then
      guard f.writable.isNone
      return {f with writable := some b}
    if name == ascii "enumerable" then
      guard f.enumerable.isNone
      return {f with enumerable := some b}
    guard (name == ascii "configurable" && f.configurable.isNone)
    return {f with configurable := some b}
  | _ => none

def changes : Plan → Option (List Objects.Properties.Fields)
  | .absent => some []
  | .revise a _ b _ => do return [← decode a,← decode b]
  | .probe a patch expected _ => do
    let _ ← decode expected
    let x ← decode a
    if let some y := patch then return [x,← decode y]
    return [x]

def target : DescriptorScripts.Expr := .name "#subject"

def first (key : Text) (attrs : DescriptorScripts.Expr) : Statement :=
  .act (.evaluate (.apply (.define false) target (string key) attrs))

def second (key : Text) (attrs : DescriptorScripts.Expr) : Statement :=
  .act (.evaluate (.apply .defineMany target (.field .literal key attrs) undef))

def code (key : Text) : Plan → List Statement
  | .absent =>
    [.declare "#desc" (some (.apply .descriptor target (string key) undef)),
     .same false (.name "#desc") undef]
  | .revise a old b next =>
    [first key a,
     .declare "#seen" (some (.logicalAnd (.apply .own target (string key) undef)
       (.equal false (.member target (string key)) (.scalar old)))),
     second key b,.check (.name "#seen"),
     .same false (.member target (string key)) (.scalar next)]
  | .probe a patch expected cleanup =>
    [first key a] ++ (patch.map (fun b => [second key b])).getD [] ++
    [.verify target (string key) expected false] ++
    (if cleanup then [.act (.delete target (string key))] else [])

def project (key : Text) (p : Plan) : List Statement :=
  .declare "#subject" (some .literal) :: code key p

def available (q : Job) : Bool :=
  DescriptorScripts.ordinaryName q.key && !excluded q.host q.key &&
  match q.host,q.plan with
  | .function,.absent => true
  | .function,_ => false
  | _,_ => true

end JsProof.Test262.DescriptorIntrinsicSlot
