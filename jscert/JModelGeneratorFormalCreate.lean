import JModelGeneratorFormalCall

/-!
An anonymous function in an array is allocated in the element context
before index zero is defined and read back. In every context an iterator
gets its own fresh identity and its prototype from the chosen function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorParameter
open Test262 Objects GeneratorFormal
open GeneratorMeta (Store key)
open Flow.Linear (Code effect fetch)

def fresh (o : Object) : Code Store ObjectId :=
  .action (fun h => some (h.allocate o)) "allocation"

theorem allocated (o : Object) (h : Store) : effect (fresh o) h = some (h.allocate o) := by
  rw [fresh,Flow.Linear.action]

def closure (site : Site) : Code Store ObjectId :=
  (fresh GeneratorMeta.prototypeObject).bind fun p =>
    fresh (GeneratorMeta.fn GeneratorMeta.generatorBase site.name 1 [GeneratorMeta.link p true])

theorem built (site : Site) (h : Store) : effect (closure site) h =
    some ((allocate h site).id,(allocate h site).heap) := by
  rw [closure,Flow.Linear.sequence,allocated,Option.bind_eq_bind,Option.bind_some,allocated]
  rfl

def element (a i : ObjectId) : Code Store ObjectId :=
  fetch (Arrays.element GeneratorFormal.empty 0 true index (entry i)) fun obj =>
  .read fun s => .write (s.setNode a obj) <|
    .read fun t => fetch (data t a index) fun
      | .object id => .done id
      | _ => .blocked "array element is not a function"

def setup : Site → Code Store ObjectId
  | .element => (fresh GeneratorFormal.empty).bind fun a =>
      (closure .element).bind (element a)
  | site => closure site

theorem installed (site : Site) :
    effect (setup site) realm = (define site).map fun b => (b.id,b.heap) := by
  cases site with
  | declaration | initializer => exact built _ _
  | element =>
    rw [setup,Flow.Linear.sequence,allocated,Option.bind_eq_bind,Option.bind_some,Flow.Linear.sequence,built,
      Option.bind_eq_bind,Option.bind_some]
    rfl

def create (i : ObjectId) : Code Store ObjectId :=
  .read fun h => fetch (data h i (key "prototype")) fun
    | .object p => fresh {prototype := some p}
    | _ => .blocked "missing generator prototype"

theorem created (b : GeneratorFormal.Binding) :
    effect (create b.id) b.heap = iterator b := by
  rw [create,effect,Flow.Linear.lookup,iterator]
  cases data b.heap b.id (key "prototype") with
  | none => rfl
  | some v =>
    cases v with
    | object => exact allocated _ _
    | _ => rfl

end JsProof.JSCert.Registered.GeneratorParameter
