import Test262IteratorMethodPairUpdate

/-! A single public field belongs to the newly constructed source.
Each next call increments that field and allocates a separate result
whose value is the old Number. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorMethodPair
open Objects Values
open IteratorTrace (Memory Cell Response data allocate stuck)
open IteratorResult (valueKey)
open IteratorInputs (userNext)
open IteratorGuest (arrays)
open ArrayCallback (indexValue)
open Assignment.Closing (Hooks)
open GeneratorMeta (V)

def origin := (IteratorRows.initial.allocate IteratorShape.ordinaryFunction).2

def create (cls : ObjectId) (start : Nat) (h : Memory) : Option (ObjectId × Memory) := do
  let (i,t) ← IteratorLazy.create h cls none
  let (.normal true,u) ← Proxies.ordinaryDefine .fresh valueKey (indexValue start) t i | none
  return (i,u)

def Created (cls : ObjectId) (start : Nat) (h : Memory) (i : ObjectId) (u : Memory) :=
  ∃ t, IteratorLazy.Created h cls none i t ∧
    Proxies.ordinaryDefine .fresh valueKey (indexValue start) t i = some (.normal true,u)

theorem created {cls start h i u} (ok : create cls start h = some (i,u)) :
    Created cls start h i u := by
  obtain ⟨⟨j,t⟩,a,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,put,rest⟩ := Assign.bind_some_iff.mp more
  split at rest
  next => cases rest; exact ⟨t,IteratorLazy.created a,put⟩
  · cases rest

def source (i : ObjectId) (self : V) (args : List V) (h : Memory) : Response :=
  if self = .object i ∧ args = [] then
    match step h i with
    | some (x,t) => allocate t (IteratorFrom.result ⟨false,.number x⟩)
    | none => stuck h
  else stuck h

theorem returned {i self args h} (ok : (data (source i self args h).2).invalid = false) :
    self = .object i ∧ args = [] ∧ ∃ x t, Incremented h i x t ∧
      source i self args h = allocate t (IteratorFrom.result ⟨false,.number x⟩) := by
  unfold source at ok ⊢
  by_cases hit : self = .object i ∧ args = []
  · rw [ite_eq_left hit] at ok ⊢
    cases ran : step h i with
    | none => rw [ran] at ok; cases ok
    | some pair =>
      cases pair with
      | mk x t => exact ⟨hit.1,hit.2,x,t,incremented ran,rfl⟩
  · rw [ite_eq_right hit] at ok; cases ok

def ops (i : ObjectId) : Hooks Cell :=
  ⟨fun fn self args h => if fn = userNext then source i self args h
    else arrays.call fn self args h,
   fun h fn => fn == userNext || arrays.callable h fn⟩

def unwrap (h : Memory) : List V → Response
  | [x] => (.normal x,h)
  | _ => stuck h

theorem unwrap_one (h : Memory) (x : V) : unwrap h [x] = (.normal x,h) := rfl

end JsProof.Test262.IteratorMethodPair
