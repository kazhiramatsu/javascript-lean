import Test262ProxyForwardRealm
import Test262CallbackValue
import ObjectGeneratorValidate

/-!
No-trap fallback calling cases. Separate inputs, expected values
and expected receiver identities. The same apply or construct request
is made after two absent handler slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyDelegate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ClassDefinition (Callable Constructible)

inductive Creator where
  | plain
  | bound (first : Nat)
  | array
  deriving Lean.ToExpr, Repr

inductive Operation where
  | own (slot : Nat) (yes no : Text)
  | bound (receiver first second other third : Nat)
  | generator (receiver first : Nat)
  | construct (kind : Creator) (input reflected : List Nat)
  deriving Lean.ToExpr, Repr

structure Program where
  operation : Operation
  entry : Entry
  expected : List V
  deriving Lean.ToExpr, Repr

def Program.arrays (p : Program) : Bool :=
  match p.operation with
  | .generator .. | .construct .array .. => true
  | _ => false

inductive Step where
  | initial | first | second | closed

structure Frame where
  id : ObjectId
  receiver : V
  arg : V
  pc : Step := .initial
  phase : Generator.Phase := .suspendedStart

structure State where
  seq : Option Frame := none
  arrays : List ObjectId := []

abbrev Memory := Heap State
abbrev Returned := Outcome State V

def baseId := 13
def baseProto := 14
def subProto := 15
def getterId := 16
def generatorProto := 17
def iteratorFn := 18
def nextFn := 19
def iteratorSymbol := 0

def record (v : Nat) := plain.put (key "foo") (.fresh (num v))

def readV (h : Memory) (i : ObjectId) (k : Key) : Option V :=
  getThrough h i k

def place (h : Memory) (args : List V) : Option (ObjectId × Memory) := do
  guard (args.length ≤ Arrays.maxLength)
  return Forward.listSite h arrayProto args

def elements (h : Memory) (i : ObjectId) (n : Nat) : Nat → Option (List V)
  | 0 => some []
  | k+1 => do
    let v ← readV h i (indexKey n)
    return v :: (← elements h i (n+1) k)

def dense (h : Memory) (i : ObjectId) (n : Nat) : Option (List V) := do
  guard (Properties.same (← readV h i lengthKey) (num n))
  elements h i 0 n

def start (h : Memory) (name : String) : Bool :=
  match Forward.route links (ProxyForward.lookup name) 3 h outerId with
  | some (.normal (.ordinary i),_) => decide (i = targetId)
  | _ => false

def Reached (h : Memory) (name : String) : Prop :=
  ∃ (n : Nat) (t : Memory), n ≤ 3 ∧
    Forward.Reaches links (ProxyForward.lookup name) h outerId n (.normal (.ordinary targetId),t)

theorem started {h name} (ok : start h name = true) : Reached h name := by
  rw [start] at ok
  split at ok
  next i t ran =>
    have eq : i = targetId := of_decide_eq_true ok
    subst i
    obtain ⟨n,bound,path⟩ := Forward.route_iff.mp ran
    exact ⟨n,t,bound,path⟩
  · contradiction

def active : Forward.Enabled State := fun _ i =>
  decide (i = targetId ∨ i = innerId ∨ i = outerId ∨ i = baseId ∨ i = otherId)

def directCall (call : BoundForward.Call State) := invokes call (fun _ _ _ _ => none)
  (fun _ _ _ _ => none)

def directBuild (build : BoundForward.Build State) := invokes (fun _ _ _ _ => none) build
  (fun _ _ _ _ => none)

theorem no_trap {h t u : Memory} (call : BoundForward.Call State)
    (first : ProxyForward.lookup "apply" h outerOwner = some (.normal none,t))
    (second : ProxyForward.lookup "apply" t handlerId = some (.normal none,u))
    (self : V) (args : List V) :
    Forward.call (directCall call) 3 h outerId self args = call u targetId self args :=
  ProxyForward.two_missing (base := fun s i => call s i self args)
    (trap := Forward.applyTrap (directCall call) self args) first second

theorem unchanged_new_target {h t u : Memory} (create : BoundForward.Build State)
    (first : ProxyForward.lookup "construct" h outerOwner = some (.normal none,t))
    (second : ProxyForward.lookup "construct" t handlerId = some (.normal none,u))
    (args : List V) (newTarget : ObjectId) :
    Forward.construct (directBuild create) 3 h outerId args newTarget =
      create u targetId args newTarget :=
  ProxyForward.two_missing (base := fun s i => create s i args newTarget)
    (trap := Forward.constructTrap (directBuild create) args newTarget) first second
end JsProof.Test262.ProxyDelegate
