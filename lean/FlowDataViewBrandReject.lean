import FlowTypedArrayBrandAtom
import FlowDataViewOrder
import Test262DataViewBrand

/-!
A method needs no fixture conversions to fail its first slot check.
The theorem quantifies over arbitrary continuations, including blocked
or effectful ones. A getter likewise ignores any capacity observer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewBrandComposition
open Objects Objects.DataViews Flow.Linear DataViewBrand
open TypedArrayBrands (Atom Store V)
open TypedArrayBrandComposition (atom atom_eq declare declare_eq)
open DataViewFlow (Trace scriptPlan)
variable {h t u : Store} {s : Statement} {es : List V} {out : Option V}
  {target : Target} {xs ys : List Statement} {p : DataViewBrand.Program}
  {strict : Bool} {v : V}


def Rejected (h : Store) (v : V) : Target → Prop
  | .method op =>
    ∀ (S : Type) (input : Conversions S) (index : DataViewFlow.Coerce S Nat)
      (value : DataViewFlow.Coerce S V) (state : S),
      Trace (DataViewFlow.ordered (DataViewTable.slots h) v op input index value)
        state (.error .brand) state
  | .getter key =>
    ∀ load, DataViews.get (DataViewTable.slots h) load v key = .error .brand

theorem untouched (missing : DataViews.read (DataViewTable.slots h) v = none) :
    Rejected h v target := by
  cases target with
  | method op =>
    intro S input index value state
    rw [Trace,trace_iff,DataViewFlow.ordered,effect,missing]
    rfl
  | getter key => exact fun load => getter_missing missing load key

def first (v : V) : Code Store Failure :=
  .read fun t =>
    match DataViews.read (DataViewTable.slots t) v with
    | none => .done .brand
    | some _ => .blocked "branded receiver"

def statement : Statement → Code Store (Option V)
  | .bind name init => (declare name init).bind fun _ => .done none
  | .test expected receiver => (atom receiver).bind fun v =>
      (first v).bind fun failure =>
        Flow.Linear.require (failure.error = expected) (.done (some v))

theorem statement_eq (s : Statement) (h : Store) :
    effect (statement s) h = step h s := by
  cases s with
  | bind name init =>
    rw [statement,resume,declare_eq,step]
    by_cases fresh : h.lookup name = none
    · simp only [guard,ite_eq_left fresh,Option.bind_eq_bind,pure,Option.bind]
      cases init.eval h with
      | none => rfl
      | some r => cases r; rfl
    · rw [guard,ite_eq_right fresh]
      rfl
  | test expected receiver =>
    rw [statement,Flow.Linear.sequence,atom_eq,step]
    apply continue_eq
    rintro ⟨v,t⟩
    dsimp only
    rw [Flow.Linear.sequence,first,effect]
    cases DataViews.read (DataViewTable.slots t) v with
    | some hit =>
      rw [guard,ite_eq_right (fun h => nomatch h.1)]
      rfl
    | none =>
      by_cases yes : Failure.brand.error = expected
      · rw [guard,ite_eq_left ⟨rfl,yes⟩]
        dsimp only [effect,Option.bind_eq_bind,Option.bind]
        rw [Flow.Linear.require,ite_eq_left yes]
        rfl
      · rw [guard,ite_eq_right (fun ok => yes ok.2)]
        dsimp only [effect,Option.bind_eq_bind,Option.bind]
        rw [Flow.Linear.require,ite_eq_right yes]
        rfl

theorem statement_iff :
    Trace (statement s) h out t ↔ Step target h s out t := by
  rw [Trace,trace_iff,statement_eq,step_iff]

end JsProof.Test262.DataViewBrandComposition
