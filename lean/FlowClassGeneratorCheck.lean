import FlowClassRegExpSiteFlagValue
import Test262RegExpExecRealm

/-! Use the actual realm at every operation. Intermediate calls read the
    current method scope and embed ordinary object effects on its heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpIterator.CloneFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode)
open StringFlags (Realm Scope)
open StringMatchIterator (ctor species)
open StringFlags.FlagFlow (handler handles methods methods_models)
open RegExpCoercion.CoerceFlow (native native_iff)
open PrimitiveHome (key)
variable {r : Realm} {g : Bool} {i : ObjectId} {s : Text}

def test {A : Type} [DecidableEq A] (x : Scope → OutcomeCode A) (want : A) : Plan Unit :=
  .read fun r => (heapCell.embed (x r.scope)).bind fun
    | .normal a => expectTrue (decide (a = want))
    | _ => .blocked "normal value expected"

theorem accepted {A : Type} [DecidableEq A] {f : Scope → OutcomeCode A} {a : A}
    (ok : Runs machine (f r.scope) r.heap (.normal a) r.heap) :
    Runs machine (test f a) r () r := by
  exact .read (.bind (heapCell.frame.mpr ⟨r.heap,ok,rfl⟩)
    ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩))

def property (i : ObjectId) (k : Key) (v : V) : Plan Unit :=
  test (fun sc => Flow.OrdinaryAccess.get (native sc) i k (.object i) 3) v

theorem fetched {k v}
    (hit : Get (StringMatchIterator.native r.scope) r.heap i k (.object i) 3 (.normal v,r.heap)) :
    Runs machine (property i k v) r () r :=
  accepted ((Flow.OrdinaryAccess.get_iff (native_iff _) ..).mpr (Objects.get_iff.mp hit))

def coerce (s : Text) : Plan Unit :=
  test (fun sc => Flow.PatternActions.text (methods sc).conversion
    (StringFlags.ops sc).strings (.primitive (.text s))) s

theorem coerced (ok : Strings.Coerced (StringFlags.ops r.scope).strings r.heap
    (.primitive (.text s)) .string StringScripts.codec.asText (.normal s,r.heap)) :
    Runs machine (coerce s) r () r :=
  accepted ((Flow.PatternActions.text_iff (ops := (StringFlags.ops r.scope).strings)
    (methods_models r.scope).convert _).mpr (Strings.coerce_iff.mpr ok))

end JsProof.Test262.RegExpIterator.CloneFlow
