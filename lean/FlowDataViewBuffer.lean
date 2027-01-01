import FlowLinearComponent
import Test262TypedArrayRun

/-!
Store-level plans for both typed arrays and DataViews. Allocation
selects the pre-push identifier. Reading a named buffer is a lookup,
without allocation or implicit conversion of a non-object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewFlow
open Objects Flow.Linear
open Flow
open TypedArrayBrands (Store Buffer Allocation V)
variable {S A B C E : Type} {s t u : S}


def allocate (a : Allocation) : Code Store V :=
  .read fun h => .write (h.push a) (.done (.object h.next))

theorem allocate_eq (h : Store) (a : Allocation) :
    effect (allocate a) h = some (h.allocate a) := rfl

def buffer : Buffer → Code Store V
  | .fresh n => allocate (.buffer (.live n))
  | .named name => .read fun h => fetch (h.lookup name) .done

theorem buffer_eq (source : Buffer) (h : Store) :
    effect (buffer source) h = source.eval h := by
  cases source with
  | fresh => rfl
  | named name =>
    rw [buffer,effect,Linear.lookup,Buffer.eval]
    cases h.lookup name <;> rfl

def assignName (name : String) (value : V) : Code Store Unit :=
  .read fun h => .write (h.declare name value) (.done ())

theorem assign_eq (name : String) (value : V) (h : Store) :
    effect (assignName name value) h = some ((),h.declare name value) := rfl

end JsProof.Test262.DataViewFlow
