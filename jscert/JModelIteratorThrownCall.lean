import JModelIteratorThrownClose

/-!
Dispatch by function identity, receiver and argument list. A getter reads its own installed descriptor, while the mapper accepts only its specified outer value and zero counter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorThrown
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist)
open IteratorTrace (Memory Cell root Response)
open GeneratorMeta (V key guarded)
open IteratorClosure (closedKey on userReturn)
open IteratorInnerThrow (Layout Site hooks context helper)
open Keyed.Constructor (nextKey doneKey valueKey)
variable {i j c fn : ObjectId} {h u t z : Memory}
  {p : IteratorInnerThrow.Program} {l : Layout} {fixed : Bool}
  {v : V} {field : IteratorClosure.Field} {call : Calls Cell} {flag : Bool}
open IteratorReplacement (Task invalid)
open IteratorInputs (callback userNext)
open ArrayCallback (indexValue)

def visit (l : Layout) (p : IteratorInnerThrow.Program) (fn id : ObjectId) : Task :=
  .read fun h =>
    if fn == userNext && id == l.outer then outer p.initial
    else if fn == IteratorStream.identityFn then .done (.normal (.object id))
    else if fn == l.innerNext && id != l.outer &&
        decide (IteratorPlan.staticRead h id nextKey = some (.object l.innerNext)) then
      inner l.error p.site
    else if IteratorInnerThrow.getterOn h id fn p.site then construct l.error true
    else invalid

def fire (l : Layout) (p : IteratorInnerThrow.Program) (fn : ObjectId) (self : V) (args : List V) :
    Task :=
  if fn == userReturn then
    if self = .object l.outer ∧ args = [] then finish l.outer p.field else invalid
  else if fn == callback then
    if self = .undef ∧ args = [indexValue p.initial,indexValue 0] then construct l.inner false
    else invalid
  else if !args.isEmpty then invalid
  else match self with
    | .object id => visit l p fn id
    | _ => invalid

theorem fire_eq (l : Layout) (p : IteratorInnerThrow.Program) (fn : ObjectId)
    (self : V) (args : List V) (h : Memory) :
    effect (fire l p fn self args) h = some ((hooks l p).call fn self args h) := by
  change _ = some (IteratorInnerThrow.invoke l p fn self args h)
  unfold fire IteratorInnerThrow.invoke
  split
  · split
    · exact finish_eq _ _ _
    · rfl
  split
  · split
    · exact map_eq _ _
    · rfl
  split
  · rfl
  cases self with
  | object id =>
    dsimp only [visit,effect]
    split
    · exact outer_eq _ _
    split
    next hit =>
      have same : fn = IteratorStream.identityFn := of_decide_eq_true hit
      rw [same,IteratorStream.identity]
      rfl
    split
    · exact inner_eq _ _ _
    split
    · exact raise_eq _ _
    · rfl
  | _ => rfl

theorem dispatch {args : List V} {exit : Objects.Completion V} :
    Ends (fire l p fn v args) h exit t ↔
      Ends (KeyedConstruction.dispatch (hooks l p) fn v args) h exit t := by
  rw [relation,Flow.Linear.runs_iff,fire_eq,relation,Flow.Linear.runs_iff]
  rfl

end JsProof.JSCert.Registered.IteratorThrown
