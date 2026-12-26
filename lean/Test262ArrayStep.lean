import Test262ArrayRealm

/-! Value-only direct array writes, inherited data and assertion steps.
ArraySetLength applies the two conversions to a stable primitive value
or a fresh wrapper with unmodified conversion methods. The range path
can only be observed by the local handler and cannot escape the script. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ArrayScripts
open Objects Values

def primitiveNumber : Datum → Option Number
  | .undef => some .nan
  | .null => some .posZero
  | .flag b => some (.ofNat (if b then 1 else 0))
  | .number n => some n
  | .text [] => some .posZero
  | .text [c] => if 48 ≤ c ∧ c ≤ 57 then some (.ofNat (c-48)) else none
  | _ => none

def toNumber (h : Realm) : V → Option Number
  | .primitive v => primitiveNumber v
  | .object i => do
    let (_,wrapped) ← h.extra.wrappers.find? (fun p => p.1 == i)
    primitiveNumber wrapped
  | .symbol _ => none

-- A writable length on a well-formed array is required. Unsupported
-- conversion paths have no result. A normal refusal is also outside this
-- script profile, which is shared by strict and non-strict modes.
inductive LengthResult where
  | updated (object : Object)
  | range

def changeLength (h : Realm) (o : Object) (v : V) : Option LengthResult := do
  let (old,true) ← Arrays.lengthOf o | none
  let number ← toNumber h v
  match Arrays.asLength number with
  | none => return .range
  | some n => do
    let (true,next) := Arrays.resize o old n | none
    return .updated next

def write (h : Realm) (id : ObjectId) (k : Key) (value : V) : Option Realm := do
  let o ← h.node id
  if id = functionProto then
    guard (k = .string (Assignments.ascii "myproperty") ∨ k = .string (Assignments.ascii "toString"))
    let d ← o.replacement k value
    return h.setNode id (o.put k d)
  guard (isArray h id)
  if k = Assign.lengthKey then
    let .updated next ← changeLength h o value | none
    return h.setNode id next
  let (n,w) ← Arrays.lengthOf o
  let (true,next) := Arrays.writeElement o n w k value | none
  return h.setNode id next

def Attempt.range (h : Realm) : Attempt → Option Realm
  | .construct (.invoke _ args) => do
    let (vs,next) ← arguments h args
    if (Arrays.construct (some arrayProto) vs).isNone then some next else none
  | .construct _ => none
  | .length b a => do
    let (id,next) ← readBase h b
    guard (isArray next id)
    let (v,ready) ← a.eval next
    let o ← ready.node id
    let .range ← changeLength ready o v | none
    return ready

def reset (h : Realm) : Option Bool → Option Realm
  | none => some h
  | some fresh => do
    guard (fresh || (lookup h "x").isSome)
    let (v,next) ← (Base.literal []).eval h
    return declare next "x" v

def compare (h : Realm) (left right : Expr) (predicate : V → V → Bool) : Option Realm := do
  let (x,next) ← left.eval h
  let (y,after) ← right.eval next
  if predicate x y then some after else none

def same (negate : Bool) (x y : V) : Bool :=
  if negate then !Properties.same x y else Properties.same x y

def strict : V → V → Bool
  | .primitive a,.primitive b => Harness.strict a b
  | x,y => Properties.same x y

def step (h : Realm) : Statement → Option Realm
  | .bind fresh name expr => do
    guard (fresh || (lookup h name).isSome)
    let (v,next) ← expr.eval h
    return declare next name v
  | .write b property expr => do
    let (id,next) ← readBase h b
    let key ← property.key
    let (v,ready) ← expr.eval next
    write ready id key v
  | .same neg lhs rhs => compare h lhs rhs (same neg)
  | .requireEqual lhs rhs _ => compare h lhs rhs strict
  | .throws op => op.range h
  | .caught setup op _ expected => do
    guard expected
    let ready ← reset h setup
    op.range ready

def execute (h : Realm) : List Statement → Option Realm
  | [] => some h
  | s :: ss => (step h s).bind (fun next => execute next ss)

def asserts : Statement → Bool
  | .bind .. | .write .. => false
  | _ => true

-- Avoid selecting scripts consisting entirely of unrelated scalar tests.
def Base.usesArray : Base → Bool
  | .invoke .. | .literal .. | .builtin .array | .builtin .arrayProto => true
  | _ => false

def Expr.usesArray : Expr → Bool
  | .base b | .read b _ | .owns b _ | .tag b | .callTag b _ | .typeof b | .proto b
  | .inherits _ b => b.usesArray
  | .instance _ => true

def Attempt.usesArray : Attempt → Bool
  | .construct b | .length b _ => b.usesArray

def usesArray : Statement → Bool
  | .bind _ _ expr => expr.usesArray
  | .write b _ expr => b.usesArray || expr.usesArray
  | .same _ a b | .requireEqual a b _ => a.usesArray || b.usesArray
  | .throws op => op.usesArray
  | .caught setup op .. => setup.isSome || op.usesArray

def check (ss : List Statement) : Bool :=
  ss.any usesArray && ss.any asserts && (execute initial ss).isSome

end JsProof.Test262.ArrayScripts
