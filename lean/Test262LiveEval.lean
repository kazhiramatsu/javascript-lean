import Test262LiveEnv

/-!
ECMA-262 §§9.1.1.5 and 10.4.6. Preserve the state of the left operand
when evaluating the right one. An abrupt completion at a top-level
statement or an unsupported operation cannot discharge a positive test.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleLive
open Values

-- Namespace [[Get]] and [[HasProperty]] share ResolveExport, but only
-- [[Get]] reads the binding. A TDZ does not hide the property.
def lookup (db : Modules.Table) (owner key : String) : Option Modules.Resolution :=
  if key == namespaceKey then some .absent else resolve db owner key

def readExport (db : Modules.Table) (s : Env) (owner key : String) : Option Completion := do
  match ← lookup db owner key with
  | .found target => localRead s target
  | .absent | .ambiguous => return .value undef

def hasExport (db : Modules.Table) (owner key : String) : Option Bool := do
  match ← lookup db owner key with
  | .found _ => return true
  | .absent | .ambiguous => return false

def member (db : Modules.Table) (s : Env) (key : String) : V → Option Completion
  | .space owner => readExport db s owner key
  | .callable _ _ (.classDecl _ (some _)) => none
  | .callable _ label _ => if key == "name" then some (.value (string label)) else none
  | .scalar .null | .scalar .undef => some (.raised .typeError)
  | _ => none

-- Call bodies use the defining module's environment even when the
-- function was reached through a renamed import or re-export.
def invoke (s : Env) (address : Location) : Callable → Call → Answer
  | .ordinary (.basic d),.apply
  | .generator d,.generatorNext
  | .classDecl (some d) _,.constructValue
  | .classDecl _ (some d),.staticName => some (.value (.scalar d),s)
  | .ordinary (.update x v d),.apply => do
    match ← setValue s ⟨address.owner,x⟩ (.scalar v) with
    | (.value _,after) => return (.value (.scalar d),after)
    | (.raised e,after) => return (.raised e,after)
  | .classDecl ..,.apply => some (.raised .typeError,s)
  | _,_ => none

def use (s : Env) (owner x : String) (k : V → Answer) : Answer := do
  match ← get s ⟨owner,x⟩ with
  | .raised e => return (.raised e,s)
  | .value v => k v

def eval (db : Modules.Table) (owner : String) (s : Env) : Expr → Answer
  | .literal d => some (.value (.scalar d),s)
  | .name x => do return (← get s ⟨owner,x⟩,s)
  | .typeOf x => use s owner x fun v => some (.value (string v.typeName),s)
  | .property x key => use s owner x fun v => do return (← member db s key v,s)
  | .nested x a b => use s owner x fun v => do
    match ← member db s a v with
    | .value mid => return (← member db s b mid,s)
    | .raised e => return (.raised e,s)
  | .has key x => use s owner x fun v => do
    let .space target := v | none
    return (.value (.scalar (.flag (← hasExport db target key))),s)
  | .call x how => use s owner x fun v => do
    let .callable site _ kind := v | none
    invoke s site kind how

def perform (db : Modules.Table) (owner : String) (s : Env) : Operation → Answer
  | .read e => eval db owner s e
  | .assign x d => setValue s ⟨owner,x⟩ (.scalar d)

def normal (r : Answer) : Option Env := do
  let (.value _,next) ← r | none
  return next

def assign (db : Modules.Table) (owner : String) (s : Env) (x : String) (rhs : Expr) :
    Option Env := do
  let (.value v,after) ← eval db owner s rhs | none
  normal (setValue after ⟨owner,x⟩ v)

-- Exact, non-negative integer addition only. The bound is checked
-- before the successor is converted back to binary64.
def successor (n : Values.Number) : Option V := do
  let (false,u) ← n.finiteUnits | none
  let m := u / 2^1074
  guard (m < 2^53 && decide (n = Number.ofNat m))
  return .scalar (.number (Number.ofNat (m+1)))

def step (db : Modules.Table) (owner : String) (s : Env) : Cmd → Option Env
  | .declaration x (.variable (some rhs))
  | .assign x rhs => assign db owner s x rhs
  | .declaration x (.lexical _ rhs) => do
    let (.value v,after) ← eval db owner s rhs | none
    initializeValue after ⟨owner,x⟩ v
  | .declaration x (.definition label kind false) =>
    let loc : Location := ⟨owner,x⟩
    initializeValue s loc (.callable loc label kind)
  | .increment x => do
    let loc : Location := ⟨owner,x⟩
    let .value (.scalar (.number n)) ← get s loc | none
    normal (setValue s loc (← successor n))
  | .observe equal a b => do
    let (.value l,middle) ← eval db owner s a | none
    let (.value r,after) ← eval db owner middle b | none
    guard (l.same r == equal)
    return after
  | .throws expected op => do
    let (.raised e,after) ← perform db owner s op | none
    guard (e == expected)
    return after
  | .empty | .declaration _ (.variable none) | .declaration _ (.definition _ _ true)
  | .request .. | .publish .. | .forward .. | .star _ => some s

def execute (db : Modules.Table) (unit : UnitSource) (s : Env) : Option Env :=
  unit.code.foldlM (step db unit.name) s

end JsProof.Test262.ModuleLive
