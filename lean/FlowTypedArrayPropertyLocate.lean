import FlowTypedArrayPropertyPrep

/-!
The first address selects an own descriptor. The final configurability
check resolves its address independently and requires that both pairs
of (object, property key) agree, including symbol identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayPropertyComposition
open Objects Flow.Linear TypedArrayProperties BuiltinProbe
open TypedArrayBrands (Store V Ref)
open TypedArrayBrandComposition (resolveRef reference_eq)
open DataViewFlow (Trace)
variable {h t u : Store} {p : Place} {e : Expectation} {pr : TypedArrayProperties.Program}
  {xs ys : List Setup} {strict : Bool}


def locate (a : Address) : Code Store (ObjectId × Key) :=
  (read a.target).bind fun base =>
    match base with
    | .object i => .done (i,propertyKey a.key)
    | _ => .blocked "object receiver required"

theorem locate_eq (a : Address) (h : Store) :
    effect (locate a) h = do return (← a.location h,h) := by
  rw [locate,Flow.Linear.sequence,read_eq,Address.location]
  cases readRef h a.target with
  | none => rfl
  | some v => cases v <;> rfl

def find (a : Address) : Code Store Place :=
  (locate a).bind fun pair => .read fun h =>
    fetch (own h pair.1 a.key) fun cell => .done ⟨pair.1,pair.2,cell⟩

theorem find_eq (a : Address) (h : Store) :
    effect (find a) h = do return (← a.find h,h) := by
  rw [find,Flow.Linear.sequence,locate_eq,Address.find]
  cases a.location h with
  | none => rfl
  | some pair =>
    obtain ⟨i,k⟩ := pair
    dsimp only [Bind.bind,pure,Option.bind,effect]
    cases own h i a.key <;> rfl

def resolve : Request → Code Store Place
  | .data a _ => find a
  | .accessors a b => (find a).bind fun p => (locate b).bind fun last =>
      Flow.Linear.require (last = (p.holder,p.key)) (.done p)

theorem resolve_eq (request : Request) (h : Store) :
    effect (resolve request) h = do return (← request.place h,h) := by
  cases request with
  | data a => exact find_eq a h
  | accessors a b =>
    rw [resolve,Flow.Linear.sequence,find_eq,Request.place]
    cases a.find h with
    | none => rfl
    | some p =>
      dsimp only [Bind.bind,pure,Option.bind]
      rw [Flow.Linear.sequence,locate_eq]
      cases b.location h with
      | none => rfl
      | some last =>
        dsimp only [Bind.bind,pure,Option.bind]
        rw [require_eq]
        cases (guard (last = (p.holder,p.key)) : Option Unit) <;> rfl

end JsProof.Test262.TypedArrayPropertyComposition
