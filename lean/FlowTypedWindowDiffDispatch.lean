import FlowTypedJoinStringify
import FlowTypedJoinSeparator
import Test262TypedWindowDiffString

/-! A generic toString lookup on a typed result resolves its join and
runs the full typed scan. A direct valueOf call returns the receiver
and drives the default-hint fallback into this same path. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowDiffComposition
open TypedWindowDiff
open TypedWindow (Row output post rebase Event Memory)
open TypedSpecies (Input original resultId)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open Values (Text)
open GeneratorMeta (V)
open Flow.Linear (Code machine effect)
open DataViewFlow (Trace)
variable {a : Snapshot} {r : Row} {h t : Memory} {e : Element} {f : Factory}
  {s : Text} {out : Objects.Completion V} {le : Bool} {mem : Bytes}
open Flow.Effect (Implements)
open Objects.Conversion (valueOfKey toStringKey)
open TypedJoinComposition (execute models_separator)

def lookupKey (id : Nat) (k : Objects.Key) : Code Memory (Objects.Completion V) :=
  if id = resultId then
    let v : V :=
      if k = valueOfKey then .object 1
      else if k = toStringKey then .object method.id
      else if k = Objects.ArrayJoin.joinKey then .object TypedJoin.method.id
      else .undef
    .done (.normal v)
  else .blocked "receiver outside projection"

theorem lookup_iff (id k) :
    Implements machine (lookupKey id k) (fun h => get h id k) := by
  intro h out t
  dsimp only
  unfold lookupKey TypedWindowDiff.get
  by_cases hit : id = resultId
  · rw [ite_eq_left hit,ite_eq_left hit]; exact Implements.done _
  · rw [ite_eq_right hit,ite_eq_right hit]; exact Implements.blocked _

def callJoin (a : Snapshot) (v self : V) (args : List V) : Code Memory (Objects.Completion V) :=
  if v = .object TypedJoin.method.id ∧ self = receiver ∧ args = [] then
    Flow.Coercion.transform (execute a undefinedSep) (Objects.Outcome.map string)
  else .blocked "unexpected join call"

theorem join_iff (a : Snapshot) (v self args) :
    Implements machine (callJoin a v self args) (fun h => (dispatch a).call h v self args) := by
  intro h out t
  dsimp only [dispatch]
  unfold callJoin
  by_cases ok : v = .object TypedJoin.method.id ∧ self = receiver ∧ args = []
  · rw [ite_eq_left ok,ite_eq_left ok]
    exact Flow.ObjectEffect.map (Flow.TypedJoining.invoke_iff
      (models_separator a undefinedSep) a.record .undef) (Objects.Outcome.map string)
  · rw [ite_eq_right ok,ite_eq_right ok]
    exact Implements.blocked _

def handlers (a : Snapshot) : Flow.JoinDispatch.Methods (List Event) Empty Empty :=
  ⟨{TypedJoinComposition.indexed a with get:=lookupKey},callJoin a⟩

theorem linked (a : Snapshot) : Flow.JoinDispatch.Models machine (handlers a) (dispatch a) :=
  ⟨⟨fun _ => Implements.blocked _,lookup_iff,fun _ _ => Implements.blocked _,
    fun _ => Implements.blocked _⟩,join_iff a⟩

def stringify (a : Snapshot) (v : V) := Flow.JoinDispatch.stringify (handlers a) (dispatch a) v

theorem stringify_iff {v : V} :
    Trace (stringify a v) h out t ↔ Objects.ArrayJoin.Stringifies (dispatch a) h v (out,t) :=
  Flow.JoinDispatch.trace (linked a)

end JsProof.Test262.TypedWindowDiffComposition
