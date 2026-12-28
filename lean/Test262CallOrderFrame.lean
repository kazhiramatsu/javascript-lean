import Test262CallOrderRead
import Test262GeneratorMetaRealm

/-!
Resolve the target before entering a body. A single fresh pair of throwing functions and their parameter-free caller use distinct identities. Assignment to a missing name creates a global binding only in sloppy mode. The final comma in the spread syntax supplies no argument and the dense iterator still advances through its done result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallOrder
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object Outcome Completion)
open Objects.CallSequence (Argument Action dispatch single collect Collected)
open RelationOrder (Store State bind num)
open GeneratorMeta (unpack repack ascii)

open Objects.Compound (chain)

inductive Body where
  | blank | third | emptySpread

def functionId := (RelationOrder.initial false).nodes.length
def Body.name : Body → String
  | .emptySpread => "foo"
  | _ => "f_arg"
def Body.length : Body → Nat
  | .third => 3
  | _ => 0

def start (b : Body) (strict : Bool) : Store :=
  let (f,h) := (RelationOrder.initial (!strict)).allocate
    (GeneratorMeta.fn 10 b.name b.length)
  bind h b.name (.object f)

def target (b : Body) : Action State Objects.CallSequence.Target :=
  fun h => do
    let f ← RelationOrder.lookup h b.name
    pure (.normal ⟨f,.undef⟩,h)

def apply (b : Body) (h : Store) (f : ObjectId) (_ : V) (vs : List V) :
    Option (Outcome State V) := do
  guard (f == functionId)
  match b,vs with
  | .blank,_ | .emptySpread,[] => pure (.normal .undef,h)
  | .third,[_,_,z] => pure (.normal z,h)
  | _,_ => none

def ops (b : Body) : Objects.Invocation.Operations State :=
  ⟨CallInvalid.calls.realm,fun _ _ _ _ => none,fun _ f => f == functionId,apply b⟩

def invoke (b : Body) (h : Store) (args : List (Argument State)) :=
  dispatch (ops b) h (target b) args

def read (name : String) : Action State V := fun h => RelationOrder.reference h name

def write (name : String) (v : V) : Action State V := fun h =>
  if h.extra.sloppy || (RelationOrder.lookup h name).isSome then
    some (.normal v,bind h name v)
  else some (RelationOrder.throwing h 17)

def copy : Action State V := fun h => chain (read "x" h) fun v t => write "y" v t

def sum : Action State V := fun h =>
  chain (read "x" h) fun x t => chain (read "y" t) fun y u => do
    let .primitive (.number a) := x | none
    let .primitive (.number b) := y | none
    let n ← Compound.ArithmeticNumber.sum a b
    pure (.normal (.primitive (.number n)),u)

def writes (n : Nat) : Argument State := single (write "x" (num n))
def reads : Argument State := single (read "x")

def addClosure (h : Store) (x : String) (message : Text) : Store :=
  let (f,t) := RelationOrder.closure h (.throwing message)
  bind t x (.object f)

def functions (strict : Bool) (x y : Text) :=
  addClosure (addClosure (start .blank strict) "x" x) "y" y

def call (name : String) : Argument State :=
  single (fun h => RelationOrder.invoke h name)

def layout : Objects.Iteration.Indexed.Layout := ⟨9,11⟩
def first (h : Store) :=
  let (id,t) := h.allocate (Objects.Arrays.build (some 11) 0 [])
  Objects.Iteration.Indexed.start t id .value

def noBody : Objects.Iteration.ArrayBody.Action State := fun _ _ => none

def spread : Argument State := fun h => do
  let last ← Objects.Iteration.ArrayBody.drain layout noBody [] (first h)
  pure (.normal [],last.heap)

theorem finish {h v t} (ok : spread h = some (.normal v,t)) :
    v = [] ∧ ∃ last, Objects.Iteration.ArrayBody.Walk layout noBody [] (first h) last ∧
      last.cursor.source = none ∧ last.heap = t := by
  obtain ⟨w,done,ok⟩ := unpack ok
  cases ok
  have walk := Objects.Iteration.ArrayBody.drained done
  exact ⟨rfl,w,walk,walk.exhausted,rfl⟩

end JsProof.Test262.CallOrder
