import ObjectIntlEmptyOptionsSyntax
import ObjectIntlEmptyOptionsFresh
import ObjectDefinePropertiesNoCall

/-!
Model the descriptor literals and the two passes of Object.defineProperties.
The heap projects to the named keys and the descriptor-query keys.
All descriptor getter functions are distinct. No hook may run during setup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.EmptyOptions
open Options (field)
open Snapshot (Family)
open Properties (DefinesMany defineProperties)
open Properties.NoCall (transfer_many silent)

def descriptor (id : Nat) : Object :=
  {prototype:=some 0,properties:=[(field "get",.fresh (.object (id+1)))]}

def descriptors (ks : List String) (id : Nat) : List Object :=
  match ks with
  | [] => []
  | _::rest => descriptor id :: {} :: descriptors rest (id+2)

def project (which : Nat → Descriptor) : List String → Nat → List (Key × Descriptor)
  | [], _ => []
  | k::ks, id => (field k,which id) :: project which ks (id+2)

def declarations (ks : List String) : Object :=
  {prototype:=some 0,properties:=project (fun i => .fresh (.object i)) ks 2}

def target (ks : List String) : Object :=
  {properties:=project (fun i => .accessor (some (i+1)) none false false) ks 2}

abbrev Store := Heap Unit
def before (ks : List String) : Store := ⟨{} :: declarations ks :: descriptors ks 2,()⟩
def installed (ks : List String) : Store := (before ks).setNode 0 (target ks)

def callable (ks : List String) (_ : Store) (id : ObjectId) : Bool :=
  decide (3 ≤ id ∧ id < 2 + 2 * ks.length ∧ id % 2 = 1)

def Installs (p : Poison) := ∀ call : Calls Unit,
  DefinesMany ⟨call,callable p.names⟩ (before p.names) 2 0 1 (.normal (.object 0),installed p.names)

theorem installation {p : Poison} (ok : defineProperties (silent (callable p.names))
    (before p.names) 2 0 1 = some (.normal (.object 0),installed p.names)) :
    Installs p := fun call => transfer_many call ok

theorem fields (f : Family) : Installs (.fields f) := by
  apply installation
  cases f <;> kernel_rfl

theorem nested : Installs .nested := by
  apply installation
  kernel_rfl

end JsProof.Objects.Intl.EmptyOptions
