import ObjectDeleteOperator

/-!
A strict delete loop with a catch that accepts only TypeError. The
assignment in the try block updates its target only on normal completion.
Works for any ordinary object and any sequence of string keys.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Deletion
open Values

namespace StrictLoop

variable {S : Type}

inductive Observation where
  | skip
  | assigned
  | caught
  deriving DecidableEq, Repr

def Observation.result (marker : Text) : Observation → Option Value
  | .skip => none
  | .assigned => some (.primitive (.flag true))
  | .caught => some (.primitive (.text marker))

theorem never_false (marker : Text) (x : Observation) :
    x.result marker ≠ some (.primitive (.flag false)) := by
  cases x <;> intro eq <;> cases eq

def iteration (ops : Compound.Property.Hooks S) (i : ObjectId) (exceptKey name : Text)
    (h : Heap S) : Option (Observation × Heap S) := do
  if name = exceptKey then return (.skip,h)
  match ← member ops true h (.object i) (.primitive (.text name)) with
  | (.normal true,t) => return (.assigned,t)
  | (.typeError,t) => return (.caught,t)
  | _ => none

inductive Visit (i : ObjectId) (exceptKey name : Text) (h : Heap S) :
    Observation → Heap S → Prop where
  | skip : name = exceptKey → Visit i exceptKey name h .skip h
  | assigned : name ≠ exceptKey → Removed h i (.string name) (.normal true,t) →
    Visit i exceptKey name h .assigned t
  | caught : name ≠ exceptKey → Removed h i (.string name) (.normal false,t) →
    Visit i exceptKey name h .caught t

variable {ops : Compound.Property.Hooks S} {i j : ObjectId} {exceptKey name : Text}
  {h t u : Heap S} {x : Observation} {o : Object}

theorem direct :
    member ops true h (.object i) (.primitive (.text name)) =
      (remove h i (.string name)).map (enforce true) := by rfl

theorem Visit.runs (ok : Visit i exceptKey name h x t) (useOps : Compound.Property.Hooks S) :
    iteration useOps i exceptKey name h = some (x,t) := by
  unfold iteration
  cases ok with
  | skip eq => rw [ite_eq_left eq]; rfl
  | assigned ne removed | caught ne removed =>
    rw [ite_eq_right ne,direct,remove_iff.mpr removed];rfl

theorem total (node : h.node i = some o) (exceptKey name : Text) :
    ∃ x t, Visit i exceptKey name h x t := by
  by_cases eq : name = exceptKey
  · exact ⟨_,_,.skip eq⟩
  cases hit : o.own (.string name) with
  | none => exact ⟨_,_,.assigned eq (.missing node hit)⟩
  | some d =>
    cases bit : d.configurable with
    | false => exact ⟨_,_,.caught eq (.locked node hit bit)⟩
    | true => exact ⟨_,_,.assigned eq (.erase node hit bit)⟩

theorem Visit.next (ok : Visit i exceptKey name h x t) (node : h.node i = some o) :
    ∃ p, t.node i = some p ∧ p.own (.string exceptKey) = o.own (.string exceptKey) := by
  cases ok with
  | skip => exact ⟨_,node,rfl⟩
  | caught _ no => cases no.denied.1;exact ⟨_,node,rfl⟩
  | assigned ne yes =>
    obtain ⟨_,_,before,after,_,_,_,frame⟩ := yes.gone
    cases Option.some.inj (before.symm.trans node)
    exact ⟨_,after,frame _ (fun eq => by injection eq with eq;exact ne eq.symm)⟩

theorem Visit.frame (ok : Visit i exceptKey name h x t) (ne : j ≠ i) :
    t.node j = h.node j := by
  cases ok with
  | skip => rfl
  | assigned _ deleted | caught _ deleted => exact (deleted.frame ne).1

inductive Walk (i : ObjectId) (exceptKey : Text) :
    Heap S → List Value → List Observation → Heap S → Prop where
  | nil {h : Heap S} : Walk i exceptKey h [] [] h
  | cons {h t u : Heap S} {name : Text} {x : Observation} :
    Visit i exceptKey name h x t → Walk i exceptKey t tail rest u →
    Walk i exceptKey h (.primitive (.text name)::tail) (x::rest) u

def run (ops : Compound.Property.Hooks S) (i : ObjectId) (exceptKey : Text)
    (h : Heap S) : List Value → Option (List Observation × Heap S)
  | [] => some ([],h)
  | .primitive (.text name)::tail => do
    let (x,t) ← iteration ops i exceptKey name h
    let (rest,u) ← run ops i exceptKey t tail
    return (x::rest,u)
  | _ => none

variable {xs : List Observation} {vs : List Value}

theorem Walk.runs (ok : Walk i exceptKey h vs xs t) (useOps : Compound.Property.Hooks S) :
    run useOps i exceptKey h vs = some (xs,t) := by
  induction ok with
  | nil => rfl
  | cons first _ ih =>
    rw [run,first.runs useOps]
    dsimp only [bind,Option.bind]
    rw [ih];rfl

theorem Walk.length (ok : Walk i exceptKey h vs xs t) : xs.length = vs.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Walk.frame (ok : Walk i exceptKey h vs xs t) (ne : j ≠ i) : t.node j = h.node j := by
  induction ok with
  | nil => rfl
  | cons first _ ih => exact ih.trans (first.frame ne)

theorem Walk.preserved (ok : Walk i exceptKey h vs xs t) (node : h.node i = some o) :
    ∃ p, t.node i = some p ∧ p.own (.string exceptKey) = o.own (.string exceptKey) := by
  induction ok generalizing o with
  | nil => exact ⟨_,node,rfl⟩
  | cons first _ ih =>
    obtain ⟨_,next,one⟩ := first.next node
    obtain ⟨p,last,two⟩ := ih next
    exact ⟨p,last,two.trans one⟩

end StrictLoop

end JsProof.Objects.Deletion
