import Test262ProxyWithProxy

/-!
Object Environment Record §§9.1.1.2.1, 9.1.1.2.5 and 9.1.1.2.6.
HasBinding consults @@unscopables only on an initial hit. The reference
retains the selected object. Reading and writing recheck HasProperty
without repeating HasBinding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
structure Reference where
  name : String
  owner : Option ObjectId
  deriving Repr

def probe (stage : Stage) (i : ObjectId) (x : String) : Eval Bool := do
  event (.lookup stage i x)
  hasProperty i x

def blocked (x : String) : V → Eval Bool
  | .object i => do return Objects.Properties.truthy (← get i (key x))
  | _ => pure false

def checkMask (i : ObjectId) (x : String) : Eval Bool := do
  let value ← get i unscopables
  return !(← blocked x value)

def hasBinding (i : ObjectId) (x : String) : Eval Bool := do
  if ← probe .resolve i x then checkMask i x else return false

def resolve (x : String) : Scope → Eval Reference
  | [] => pure ⟨x,none⟩
  | i::rest => do
    if ← hasBinding i x then return ⟨x,some i⟩
    resolve x rest

def readBinding (i : ObjectId) (x : String) (strict : Bool) : Eval V := do
  if ← probe .read i x then get i (key x)
  else if strict then throwFault .bindingGone
  else return .undef

def writeBinding (i : ObjectId) (x : String) (v : V) (strict : Bool) : Eval Unit := do
  let found ← probe .write i x
  if !found && strict then return ← throwFault .bindingGone
  set i x v

def RefRead (strict : Bool) (r : Reference) : Eval V :=
  match r.owner with
  | none => inspectWorld fun s => s.global r.name
  | some i => readBinding i r.name strict

def RefWrite (strict : Bool) (r : Reference) (v : V) : Eval Unit :=
  match r.owner with
  | none => alter fun s => s.assign r.name v
  | some i => writeBinding i r.name v strict

def readName (scope : Scope) (strict : Bool) (x : String) : Eval V := do
  RefRead strict (← resolve x scope)

def value (scope : Scope) (strict : Bool) : Atom → Eval V
  | .name x => readName scope strict x
  | a => action fun s => s.raw scope a

def update (strict : Bool) (r : Reference) (step : V) : Eval Unit := do
  let old ← RefRead strict r
  let next ← add old step
  RefWrite strict r next

def operation (scope : Scope) (strict : Bool) : Op → Eval Unit
  | .read x invoke => do
    let v ← readName scope strict x
    if invoke then
      need (decide (v = Objects.Value.object objectCtor))
      -- Object() with no arguments allocates an unused fresh object.
      let _ ← action fun s => some (s.fresh ProxyCall.dataObject)
      pure ()
  | .store x rhs => do
    let ref ← resolve x scope
    let v ← value scope strict rhs
    RefWrite strict ref v
  | .update x step => do update strict (← resolve x scope) step

def enter (scope : Scope) : Entry → Eval Scope
  | .variableRef x record => do
    let i ← object (← readName scope false x)
    let holder ← if record then inspectWorld (fun s => find i s.records) else pure i
    let s ← readWorld
    need ((s.ordinary holder).isSome || (find holder s.wrappers).isSome)
    return holder::scope
  | .assign x obj => do
    let ref ← resolve x scope
    need ref.owner.isNone
    let i ← action fun s => s.literal scope obj
    RefWrite false ref (.object i)
    return i::scope

def entries : Scope → List Entry → Eval Scope
  | scope,[] => pure scope
  | scope,c::cs => do entries (← enter scope c) cs

def globalValue (scope : Scope) (x : String) (expected : ObjectId) : Eval Unit := do
  let v ← readName scope false x
  need (decide (v = Objects.Value.object expected))

def same (a b : V) : Eval Unit := do
  need (decide (a = b))
  event (.same a)

def statement (scope : Scope) : Statement → Eval Unit
  | .effect op => operation scope false op
  | .same a b => do
    globalValue scope "assert" assertionFn
    let x ← value scope false a
    let y ← value scope false b
    same x y
  | .raises k strict op => do
    globalValue scope "assert" assertionFn
    globalValue scope k.name k.ctor
    catches k (operation scope strict op)

def statements (scope : Scope) : List Statement → Eval Unit
  | [] => pure ()
  | stmt::rest => do
    statement scope stmt
    statements scope rest

def block (b : Block) : Eval Unit := do
  let scope ← entries [] b.entries
  statements scope b.body
end JsProof.Test262.ProxyWith
