import Test262IntlStyleDigitsScene

/-!
Read the digit options from the object referenced by the actual argument.
The fresh formatter is returned in either legacy mode. Project only the
two slots observed by these Scripts, leaving CurrencyDigits parametric.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlStyleDigits
open Values Objects


open Objects.Intl.StyleDigits
open Objects.Intl.Digits.Access (read Walk walk plain peek)
open IntlConstruction (calls)
open GeneratorMeta (Store V)
open Scene (stage beginCall)

def finish (d : CurrencyDigits) (n : Notation) (code : Text) : Intl.Resolve.Continue Unit (Nat × Intl.Digits.Limits) :=
  fun i _ options h => do
    let .object ref := options | none
    let o ← h.node ref
    let a ← read o
    let p ← compute a n (defaults d n code)
    let f ← p.fraction
    return (.normal (i,f),h)

def run (d : CurrencyDigits) (n : Notation) (code : Text) (path : Scene.Request) :=
  beginCall path (bag n code) (finish d n code)

structure Constructed (d : CurrencyDigits) (n : Notation) (code : Text) (path : Scene.Request) : Prop where
  named : IntlConstruction.Selected .number (Scene.start (bag n code))
  allocated : (stage path (bag n code)).node 18 = some (ConstructorRealm.instanceObject IntlConstruction.proto)
  prepared : ∀ box, (Intl.Options.Site.mk .number false).prepare box (stage path (bag n code))
    (.object 17) = some ⟨.normal 17,stage path (bag n code),[]⟩
  ordered : Walk calls (stage path (bag n code)) 17 (bag n code) (Intl.Options.names .number)
  initialized : Initialized d n code
  slots : run d n code path = some (.normal (18,result d n code),stage path (bag n code))
  returned : ∀ enabled, Intl.Legacy.chain Scene.ordinary enabled path.target path.receiver 18
    (stage path (bag n code)) = some (.normal (.object 18),stage path (bag n code))

theorem constructed (d : CurrencyDigits) (n : Notation) {code : Text} (path : Scene.Request)
    (ok : Intl.Catalogue.currency code = true) : Constructed d n code path := by
  have choices := initialized d n ok
  have node : (stage path (bag n code)).node 17 = some (bag n code) := by cases path <;> rfl
  have root : (stage path (bag n code)).node 0 = some {} := by cases path <;> rfl
  refine ⟨Scene.selected _,by cases path <;> rfl,fun _ => rfl,
    walk calls root node (plain _) _,choices,?_,Scene.returned _ _⟩
  rw [run,Scene.invoked,finish]
  rw [node]
  change (read (bag n code)).bind _ = _
  rw [extracted]
  change (compute {} n (defaults d n code)).bind _ = _
  rw [choices.computed]
  change (parts d n code).fraction.bind _ = _
  rw [choices.fraction]
  rfl

end JsProof.Test262.IntlStyleDigits
