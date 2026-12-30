import Test262IntlPoisonTargetRealm

/-!
With a real Proxy newTarget the get trap must receive the handler,
target, prototype string and proxy receiver. An abrupt return skips
post-trap validation. Exhaustion or a different exception cannot pass.
The argument list comes from Reflect.construct's ordinary array reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPoisonTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlConstruction (calls access ctor proto)
open ConstructorRealm (protoKey)
open Proxies.Forward (Queries read ordinaryLookup only_trap)
open Intl.Allocate (Initializer)
open Reflection

def errorObject := (ConstructorRealm.instanceObject errorProto).put (key "message") (.fresh (str ""))
def final (k : Kind) := ((initial k).allocate errorObject).2
def exception : V := .object raised

def throw (h : Store) : Outcome Unit V :=
  let (id,t) := h.allocate errorObject
  (.throwValue (.object id),t)

def body (h : Store) (target : ObjectId) (property : Key) :=
  if property = protoKey then some (throw h)
  else Objects.get calls h target property (.object target) h.nodes.length

def queries : Queries Unit where
  links := links
  readMethod := ordinaryLookup calls (fun _ i => decide (i = getId)) (key "get")
  hasMethod := fun _ _ => none
  accessors := calls
  trap h method self values := do
    guard (method = getId ∧ self = .object handler)
    let [.object target,.primitive (.text name),.object receiver] := values | none
    guard (target = dynamicId ∧ receiver = proxy)
    body h target (.string name)

def lookup : Intl.Allocate.Lookup Unit := fun h i attr self =>
  read queries attr self 2 h i

def build (k : Kind) (next : Initializer Unit ObjectId) : BoundForward.Build Unit :=
  fun h active actual target =>
    if active = ctor then
      Intl.Allocate.begin k.service active (some target) actual h lookup (IntlConstruction.ops h)
        (fun _ => proto) next
    else none

def Reflects (k : Kind) (next : Initializer Unit ObjectId) : Prop :=
  Construct.run enabled (ArrayCallback.Dense.base calls) ([] : List V).length (build k next)
    (initial k) (.object ctor) (.object args) (some (.object proxy)) =
      some (.throwValue exception,final k)

structure Raised (k : Kind) : Prop where
  fresh : Ready k
  selected : queries.readMethod (initial k) handler = some (.normal (some getId),initial k)
  trap : queries.trap (initial k) getId (.object handler)
    [.object dynamicId,str "prototype",.object proxy] = some (.throwValue exception,final k)
  interrupted : lookup (initial k) proxy protoKey (.object proxy) =
    some (.throwValue exception,final k)
  normalControl : lookup (initial k) dynamicId protoKey (.object dynamicId) =
    some (.normal (.object valueProto),initial k)
  differentKey : lookup (initial k) proxy (key "name") (.object proxy) =
    some (.normal (str "anonymous"),initial k)
  propagated : ∀ next, Reflects k next
  distinct : (initial k).node raised = none
  error : (final k).node raised = some errorObject
  caught : access (final k) raised (key "constructor") (.object errors)
  empty : access (final k) raised (key "message") (str "")

theorem raisedHere (k : Kind) : Raised k := by
  have valid := ready k
  have pick : queries.readMethod (initial k) handler = some (.normal (some getId),initial k) := by
    cases k <;> kernel_rfl
  have ran : queries.trap (initial k) getId (.object handler)
      [.object dynamicId,str "prototype",.object proxy] = some (.throwValue exception,final k) := by
    cases k <;> kernel_rfl
  have stopped : lookup (initial k) proxy protoKey (.object proxy) =
      some (.throwValue exception,final k) := by
    unfold lookup Proxies.Forward.read
    rw [only_trap (links:=queries.links) (h:=initial k) (i:=proxy) (target:=dynamicId)
      (owner:=handler) (lookup:=queries.readMethod) (t:=initial k) (f:=getId) rfl pick]
    cases k <;> kernel_rfl
  refine ⟨valid,pick,ran,stopped,?_,?_,?_,?_,?_,get_iff.mpr ?_,get_iff.mpr ?_⟩
  · cases k <;> kernel_rfl
  · cases k <;> kernel_rfl
  · intro next
    have provided := FunctionDispatch.DenseApply.collected calls valid.argument (by decide)
    have halted : build k next (initial k) ctor [] proxy = some (.throwValue exception,final k) := by
      rw [build,ite_eq_left rfl]
      exact Intl.Allocate.abrupt stopped k.service ctor [] (IntlConstruction.ops (initial k))
        (fun _ => proto) next
    rw [Reflects,Construct.collected valid.checked provided,halted];rfl
  all_goals cases k <;> kernel_rfl

end JsProof.Test262.IntlPoisonTarget
