import ObjectFunctionDispatch
import ObjectArgumentsList

/-! ECMA-262 (2025) §7.3.19 CreateListFromArrayLike on dense own
data. Read length before the first index, then each index exactly in
ascending order. An accessor, a hole, a nonnumeric length or a length
outside the chosen resource bound takes the script outside this
provider's domain. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.FunctionDispatch.Dense
open Arguments.Apply
open Assign (indexKey lengthKey)
open ArraySearch (toLength truncate)
variable {S : Type} {h t : Heap S} {i : ObjectId} {v : Value} {k : Key}
  {start len bound : Nat} {xs : List Value}

def data (h : Heap S) (i : ObjectId) (k : Key) : Option Value := do
  let obj ← h.node i
  let .data x _ _ _ ← obj.own k | none
  return x

theorem accessed (ok : data h i k = some v) (call : Calls S) :
    Get call h i k (.object i) 1 (.normal v,h) := by
  obtain ⟨o,node,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨d,own,part⟩ := Assign.bind_some_iff.mp more
  cases d with
  | data => cases part; exact ⟨_,.own node own,.data⟩
  | accessor => cases part

def items (h : Heap S) (i : ObjectId) (start : Nat) : Nat → Option (List Value)
  | 0 => some []
  | n+1 => do
    let x ← data h i (indexKey start)
    let rest ← items h i (start+1) n
    return x::rest

theorem ascending (ok : items h i start len = some xs) (call : Calls S) :
    Items call h i start len xs := by
  induction len generalizing xs start with
  | zero => cases ok; exact .done
  | succ n ih =>
    obtain ⟨x,first,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨ys,rest,eq⟩ := Assign.bind_some_iff.mp more
    cases eq
    exact .next (accessed first call) (ih rest)

def provide (bound : Nat) : ListFrom S := fun h i => do
  let .primitive (.number x) ← data h i lengthKey | none
  let n := toLength (truncate x)
  guard (decide (n ≤ bound))
  let vs ← items h i 0 n
  return (.normal vs,h)

theorem ordered (ok : provide bound h i = some (.normal xs,t)) (call : Calls S) :
    t = h ∧ Listed call h i xs := by
  obtain ⟨v,first,more⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | primitive d =>
    cases d with
    | number x =>
      obtain ⟨_,_,tail⟩ := Assign.bind_some_iff.mp more
      obtain ⟨ys,read,eq⟩ := Assign.bind_some_iff.mp tail
      cases eq
      exact ⟨rfl,x,accessed first call,ascending read call⟩
    | _ => cases more
  | _ => cases more

theorem original {vs : List Value} {p : ObjectId}
    (node : h.node i = some (Arguments.visible p vs))
    (small : vs.length ≤ Arrays.maxLength)
    (ok : provide bound h i = some (.normal xs,t)) : t = h ∧ xs = vs := by
  let noGetters : Calls S := fun _ _ _ s => (.typeError,s)
  obtain ⟨eq,trace⟩ := ordered ok noGetters
  exact ⟨eq,Arguments.Apply.unique trace (visible_list node small noGetters)⟩

theorem single {read : ListFrom S} :
    collect read h (.call [.object i]) = some (.normal [.object i],h) := rfl

theorem expanded {vs : List Value} {p : ObjectId}
    (node : h.node i = some (Arguments.visible p vs))
    (small : vs.length ≤ Arrays.maxLength)
    (ok : collect (provide bound) h (.apply (.object i)) = some (.normal xs,t)) :
    t = h ∧ xs = vs :=
  original node small ok

end JsProof.Objects.FunctionDispatch.Dense
