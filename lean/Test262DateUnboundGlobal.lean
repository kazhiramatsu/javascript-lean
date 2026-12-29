import Test262DateJSONRealm
import ObjectArrayDenseForEach
import ObjectDefineProperty
import ObjectGlobalBinding
import Test262DescriptorRules

/-!
A Script creates its var binding, then installs poisoned accessors
on the global object. The forEach callback receives that object as
the explicit thisArg. No key in the dense input array is skipped.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateUnbound
open Objects
open GeneratorMeta (V key)
open DateJSONRealm (world)
open TopLevel (Env Goal)
open ArrayCallback (indexValue)
open ArrayCallback.Dense (buffer)

abbrev H := Heap Unit
def global : ObjectId := 20
def array : ObjectId := 21
def callback : ObjectId := 22

def value : Key → V
  | .string units => .primitive (.text units)
  | .symbol id => .symbol id

def property : V → Option Key
  | .primitive (.text units) => some (.string units)
  | .symbol id => some (.symbol id)
  | _ => none

theorem value_key (k : Key) : property (value k) = some k := by cases k <;> rfl

def fresh : Env := {target := {prototype := some 7}}

def start (env : Env) (ks : List Key) : H :=
  (world () [env.target,buffer (some 8) (ks.map value),DateHintRealm.fn]).heap

def poison : Calls Unit := fun _ _ _ h => (.throwValue .undef,h)

def bag (fn : ObjectId) :=
  ({prototype := some 7} : Object).put (key "get") (Descriptor.fresh (.object fn))

def add (h : H) : H :=
  ((h.allocate (bag (h.nodes.length+1))).2.allocate DateHintRealm.fn).2

def hooks (id : ObjectId) : Properties.Hooks Unit := ⟨poison,fun _ i => decide (i = id)⟩

def install (h : H) (k : Key) : Option (Outcome Unit V) :=
  Properties.defineProperty .object (hooks (h.nodes.length+1)) (add h) 2 (.object global) k
    (.object h.nodes.length)

def body (h : H) (request : ArrayCallback.Invocation) : Option (Outcome Unit V) := do
  guard (decide (request.thisArg = .object global ∧ request.callback = .object callback))
  let x::_ ← some request.args | none
  let k ← property x
  let result ← install h k
  guard (decide (result.1 = .normal (.object global)))
  return (.normal .undef,result.2)

def ops : ArrayCallback.Ops Unit where
  base := ArrayCallback.Dense.base poison
  callable _ f := decide (f = .object callback)
  invoke := body
  allocate := fun _ _ _ => none
  create := fun _ _ _ _ => none

def request : ArrayCallback.Request :=
  ⟨.forEach,.object array,.object callback,some (.object global)⟩

def events : Nat → List Key → List ArrayCallback.Event
  | _,[] => []
  | n,k::ks =>
    ⟨n,.normal (some (value k)),some ⟨.object callback,.object global,
      [value k,indexValue n,.object array]⟩⟩ :: events (n+1) ks

theorem visits (n : Nat) (ks : List Key) : (events n ks).length = ks.length := by
  induction ks generalizing n with
  | nil => rfl
  | cons k ks ih => rw [events,List.length_cons,ih,List.length_cons]

theorem body_defines {h : H} {n : Nat} {k t}
    (ok : body h ⟨.object callback,.object global,[value k,indexValue n,.object array]⟩ =
        some (.normal .undef,t)) :
    ∃ d mid before after,
      Properties.toDescriptor (hooks (h.nodes.length+1)) (add h) 2 (.object h.nodes.length) =
        some (.normal d,mid) ∧ d.valid = true ∧ mid.node global = some before ∧
      Properties.Applied before k d after ∧ t.node global = some after ∧
      t = mid.setNode global after := by
  unfold body at ok
  obtain ⟨_,ok⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨_,eq,ok⟩ := Assign.bind_some_iff.mp ok
  cases eq
  obtain ⟨attr,got,ok⟩ := Assign.bind_some_iff.mp ok
  rw [value_key] at got
  cases got
  obtain ⟨⟨tag,u⟩,hit,eq⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨good,rest⟩ := DescriptorScripts.guard_then.mp eq
  have eq : tag = .normal (.object global) := of_decide_eq_true good
  cases eq
  cases rest
  exact Properties.successful_definition hit

def loop (env : Env) (ks : List Key) : Option H := do
  let trail ← ArrayCallback.run ops (start env ks) request ks.length
  guard (decide (trail.result = .normal .undef ∧ trail.events = events 0 ks))
  return trail.heap

theorem looped {env ks t} (ok : loop env ks = some t) :
    ArrayCallback.Executes ops (start env ks) request ⟨.normal .undef,t,events 0 ks⟩ := by
  unfold loop at ok
  obtain ⟨⟨result,u,calls⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨good,endHeap⟩ := DescriptorScripts.guard_then.mp rest
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true good
  cases endHeap
  exact (ArrayCallback.run_iff.mp ran).1

end JsProof.Test262.DateUnbound
