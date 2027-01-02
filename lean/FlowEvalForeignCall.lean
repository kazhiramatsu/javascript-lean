import FlowEvalForeignEnter

/-!
Lexical lookup precedes the identity check. A direct-eval spelling
bound to another realm's intrinsic still takes the indirect route.
The unselected frame survives unchanged for every terminating call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalForeignComposition
open Flow.Linear
open GeneratorMeta (V key ascii num)
open Values (Text)
open EvalCells (Store top root inside localFrame localId)
open EvalCellsComposition (readValue readValue_iff readValue_eq reserve declare declare_eq)
open EvalOtherRealm (Realm Realms evalId otherRef otherEvalRef reference fresh)
open EvalOtherRealmComposition (atRealm at_eq at_iff indirect routed allocate)
open EvalForeign (text allocated before after home away finalState)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique lift_store)
variable {s t u : Store} {w z : Realms} {v : V} {caller : Bool} {code outer remote : Text}
  {p : EvalForeign.Program}

def loading : Code Realms Nat :=
  (atRealm .home (readValue inside localFrame "eval")).bind fun
  | .object id => .done id
  | _ => .blocked "eval binding is not an object"

theorem loading_eq (w) :
    effect loading w = (EvalForeign.loading w.home).map fun id => (id,w) := by
  rw [loading,sequence,at_eq,readValue_eq,EvalForeign.loading]
  change ((Option.map _ (Option.map _ (EvalCells.readValue w.home inside localFrame "eval"))) >>= _) = _
  cases EvalCells.readValue w.home inside localFrame "eval" with
  | none => rfl
  | some value => cases value <;> rfl

def dispatch (caller : Bool) (code : Text) : Code Realms Unit :=
  loading.bind fun id => require (id ≠ evalId) <|
    (indirect EvalForeign.engine emit id code caller).bind fun
    | .normal .undef => .done ()
    | _ => .blocked "unhandled completion"

theorem dispatch_eq (caller code w) :
    store (dispatch caller code) w = EvalForeign.dispatch w caller code := by
  rw [dispatch,store_bind,loading_eq,EvalForeign.dispatch]
  cases EvalForeign.loading w.home with
  | none => rfl
  | some id =>
    dsimp only [Bind.bind,Option.bind,Option.map]
    rw [store_require]
    apply continue_eq; intro _
    rw [store_bind,indirect,Flow.Linear.lookup]
    cases reference id with
    | none => rfl
    | some pair =>
      obtain ⟨r,k⟩ := pair
      dsimp only [Bind.bind,Option.bind]
      rw [require_eq]
      by_cases same : k = evalId
      · rw [AnnexProperty.permit same,at_eq,EvalTransfer.perform_eq modeled]
        unfold text
        cases EvalResult.perform EvalForeign.engine true ⟨caller,false⟩ (.primitive (.text code))
            (w.atRealm r) with
        | none => rfl
        | some pair =>
          obtain ⟨c,u⟩ := pair
          cases c with
          | normal v => cases v with
            | primitive x => cases x <;> rfl
            | _ => rfl
          | _ => rfl
      · unfold guard;rw [ite_eq_right same]; rfl

theorem dispatch_iff :
    Trace (dispatch caller code) w () z ↔ EvalForeign.dispatch w caller code = some z := by
  rw [Trace,store_trace,dispatch_eq]

theorem selected (source : EvalForeign.inner code = some remote) (outer caller) :
    Trace (dispatch caller code) (before outer) () (after outer remote) :=
  dispatch_iff.mpr (EvalForeign.selected source outer caller).2.2

theorem isolated (ran : Trace (dispatch caller code) (before outer) () z) :
    z.home = home outer := EvalForeign.isolated (dispatch_iff.mp ran)

end JsProof.Test262.EvalForeignComposition
