import ObjectIntlCompare
import Test262IntlRangeErrorsSetup
import ObjectIntlEmptyOptionsFresh

/-!
Default Construct(%Intl.Collator%, «undefined, undefined»). Every comparison starts from an ordinary realm projection with unmodified prototypes. Only a successful sequence reaches the host comparator. Localized weights are not chosen by this theorem.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCompare
open Values Objects


open Objects.Intl
open IntlRangeErrors (Setup)
open IntlConstruction (ctor proto initial ops)
open Compare (Comparator)

abbrev Realm := Heap Unit
def frame := initial .collator
def ready := (frame.allocate (ConstructorRealm.instanceObject proto)).2

def prepare (box : Assign.Ops Unit) (cmp : Comparator) (s t : Text) :
    Resolve.Continue Unit Number := fun _ _ value h => do
  let trace ← (Options.Site.mk .collator false).prepare box h value
  let .normal i := trace.result | none
  Options.inspect .collator IntlConstruction.calls i (fun u => some (.normal (cmp s t),u))
    (Options.keys .collator) trace.heap

def compare (box : Assign.Ops Unit) (cmp : Comparator) (s t : Text) :=
  Resolve.construct .collator (ops frame) (fun _ => proto) ctor Setup.indexOps
    .undef .undef frame (prepare box cmp s t)

def Constructed := ∀ (box : Assign.Ops Unit) cmp s t,
  compare box cmp s t = some (.normal (cmp s t),EmptyOptions.fresh ready)

theorem constructed : Constructed := by
  have env : IntlConstruction.Selected .collator frame := by
    apply IntlConstruction.selected;kernel_rfl
  have allocated : instanceAt (ops frame) (fun _ => proto) ctor frame =
      some (.normal frame.nodes.length,ready) := by
    have p : Get (ops frame).calls frame ctor ConstructorRealm.protoKey (.object ctor)
        (ops frame).fuel (.normal (.object proto),frame) := env.prototype
    rw [instanceAt,ConstructorRealm.own_object p];rfl
  have service : Service.collator ≠ .display := by decide
  intro box cmp s t
  rw [compare,Resolve.allocated allocated]
  change prepare box cmp s t frame.nodes.length [] .undef ready = _
  unfold prepare
  rw [(EmptyOptions.clean service ready).prepares]
  exact EmptyOptions.isolated service _ _ _ _

end JsProof.Test262.IntlCompare
