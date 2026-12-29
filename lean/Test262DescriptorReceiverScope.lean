import Test262DescriptorReceiverWorld

/-! Enforce disjoint binding roles. A projected function, array or
global object can be used as a descriptor. No user expression can
read a projected callable, its arity, an index or an internal alias.
The object being defined is an ordinary literal. Every user binding
is declared exactly once. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorReceiver
open DescriptorScripts (Statement Body)
open DescriptorView (Family Term)
open Assignments (ascii)

inductive Role where
  | sink | carrier | scalar | handler | localValue | loop
  deriving DecidableEq

abbrev Context := List (String × Role)

def role : Option Term → Role
  | some .literal => .sink
  | some (.instance _) | some (.field .literal _ (.name "#this")) => .carrier
  | some (.scalar _) => .scalar
  | some (.closure _) => .handler
  | _ => .localValue

def names : Statement → Context
  | .declare x v => [(x,role v)]
  | .enumerate x .. => [(x,.loop)]
  | _ => []

def unique : List String → Bool
  | [] => true
  | x :: more => !more.contains x && unique more

def named (ctx : Context) (expected : Role) (x : String) : Bool :=
  decide (ctx.lookup x = some expected)

def localValue (ctx : Context) (x : String) :=
  named ctx .scalar x || named ctx .localValue x

def projectedName (x : String) :=
  x == functionSource || x == Family.array.owner

def prototype (x : String) :=
  x == functionTarget || x == Family.array.target

def namespaceObject (x : String) := x == "#JSON" || x == "#Math"

def carrier (ctx : Context) (x : String) :=
  x == "#this" || named ctx .carrier x

def body (ctx : Context) : Body → Bool
  | .constant _ | .empty => true
  | .write x | .read x => named ctx .scalar x
  | _ => false

def attributeValue (ctx : Context) : Term → Bool
  | .scalar _ => true
  | .closure b => body ctx b
  | .name x => named ctx .handler x
  | _ => false

def truthField (k : Values.Text) : Bool :=
  ["enumerable","configurable","writable"].any (fun f => k == ascii f)

def descriptor (ctx : Context) : Term → Bool
  | .name x => carrier ctx x
  | .field .literal k (.name "#this") => truthField k
  | _ => false

def attributes (ctx : Context) : Term → Bool
  | .field .literal k v => DescriptorView.descriptorName k && attributeValue ctx v
  | _ => false

def facts (ctx : Context) : Term → Bool
  | .literal => true
  | .field rest k (.scalar _) => DescriptorView.descriptorName k && facts ctx rest
  | _ => false

def pureValue (ctx : Context) : Term → Bool
  | .scalar _ => true
  | .name x => localValue ctx x
  | .member (.name x) k | .apply .own (.name x) k _ =>
    named ctx .sink x && DescriptorView.key k
  | .negative t => pureValue ctx t
  | .equal _ a b | .logicalAnd a b => pureValue ctx a && pureValue ctx b
  | _ => false

theorem no_invocation (ctx : Context) (fn : String) :
    pureValue ctx (.call fn) = false ∧ attributeValue ctx (.call fn) = false ∧
      descriptor ctx (.call fn) = false := ⟨rfl,rfl,rfl⟩

theorem no_disclosure {ctx x} (hidden : named ctx .carrier x = true) :
    pureValue ctx (.name x) = false ∧ attributeValue ctx (.name x) = false := by
  have looked := of_decide_eq_true hidden
  rw [pureValue,localValue,attributeValue,named,named,named,looked]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.DescriptorReceiver
