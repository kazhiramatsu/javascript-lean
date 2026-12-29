import Test262JSONCallbackCall

/-! Read live data or invoke a getter with the original receiver.
The partial accessor computation is checked before using the total
ordinary Get relation. Unsupported calls cannot stand in for throws.
The active stack is inspected after the hook and the replacer. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONCallback
open Objects
open GeneratorMeta (V)
open Values (Text)
open JSONMethodState (State Info asPlain)
open Objects.Assign (bind_some_iff)

def calls (slots : Table) : Calls Info := fun id receiver args s =>
  (invoke slots s id receiver args).getD (.typeError,s)

def descriptor (slots : Table) (s : State) (receiver : V) :
    Option Descriptor → Option (Outcome Info V)
  | some (.accessor (some id) _ _ _) => invoke slots s id receiver []
  | d => some (readDescriptor (calls slots) s receiver d)

theorem descriptor_exact {slots s receiver d out}
    (ok : descriptor slots s receiver d = some out) :
    readDescriptor (calls slots) s receiver d = out := by
  cases d with
  | none => exact Option.some.inj ok
  | some value =>
    cases value with
    | data => exact Option.some.inj ok
    | accessor fn setter enumerable configurable =>
      cases fn with
      | none => exact Option.some.inj ok
      | some id =>
        change invoke slots s id receiver [] = some out at ok
        change (invoke slots s id receiver []).getD _ = out
        rw [ok]
        rfl

def read (slots : Table) (s : State) (i : ObjectId) (k : Text) :
    Option (Outcome Info V) := do
  let hit ← Objects.search s i (.string k) s.nodes.length
  if JSONStringRealm.inherited k && hit.isNone then none
  else descriptor slots s (.object i) (hit.map Found.descriptor)

def getV (slots : Table) (s : State) : V → Text → Option (Outcome Info V)
  | .object i,k => read slots s i k
  | v,k => JSONMethodHooks.read s v k

theorem getter {slots s i k out}
    (ok : getV slots s (.object i) k = some out) :
    Get (calls slots) s i (.string k) (.object i) s.nodes.length out := by
  rw [getV,read] at ok
  obtain ⟨hit,found,ok⟩ := bind_some_iff.mp ok
  split at ok
  · cases ok
  · apply get_iff.mpr
    rw [Objects.get,found]
    exact congrArg some (descriptor_exact ok)

theorem getter_call {slots s i k owner f setter e c out}
    (found : Objects.search s i (.string k) s.nodes.length =
      some (some ⟨owner,.accessor (some f) setter e c⟩))
    (ok : read slots s i k = some out) :
    Invoked slots s f (.object i) [] out := by
  rw [read,found] at ok
  apply invoked
  simpa only [Option.bind_eq_bind,Option.bind,Option.isNone_some,Bool.and_false,
    Bool.false_eq_true,ite_false,Option.map,descriptor] using ok

def ops (slots : Table) (s : State) : JSONSetup.Ops Info :=
  { JSONMethodHooks.ops s with writer :=
    { JSONMethodHooks.writer s with getV := getV slots,call := invoke slots } }

theorem after_callbacks {S : Type} {api : JSONWrite.Ops S} {s t u : Heap S}
    {frame : JSONWrite.Frame} {n holder k i array}
    (ready : JSONWrite.Prepare api frame.settings.filter s holder k (.normal (.value (.object i)),t))
    (objectOnly : api.callable i = false)
    (brand : api.isArray t i = some (.normal array,u))
    (active : i ∈ frame.stack) :
    JSONWrite.Trace api (n+1) frame s holder k (.typeError,u) := by
  rw [JSONWrite.Trace]
  refine Reviver.Through.normal ready ?_
  rw [JSONWrite.Emit,objectOnly]
  exact Reviver.Through.normal brand (JSONWrite.cycle active array u)

theorem enter_fresh {S : Type} {api : JSONWrite.Ops S} {visit : JSONWrite.Visit S}
    {s : Heap S} {frame : JSONWrite.Frame} {i array out}
    (fresh : i ∉ frame.stack) :
    JSONWrite.Container api visit frame i array s out ↔
      Reviver.Through (JSONWrite.Fields api frame.settings.filter i array s)
        (JSONWrite.Gather visit frame i array) out := by
  rw [JSONWrite.Container,ite_eq_right (fun hit => fresh ((JSONWrite.repeats_iff ..).mp hit))]

end JsProof.Test262.JSONCallback
