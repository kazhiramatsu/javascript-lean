import Test262IteratorGuestLazy

/-! A methods array of single-argument arrows. Each invocation
allocates its own callback after the property lookup. The resulting
helper captures that callback and the source's next method. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRows
open Objects
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell arrayProto arrayObject valuesFn)
open IteratorPlan (Apply Argument hidden)
open IteratorForeign (Read access read)
open IteratorGuest (Param Bound argument Enter entered enter)
open Assignment.Closing (Hooks)

def initial := IteratorClosure.realm.setNode arrayProto
  (arrayObject.put (key "values") (hidden valuesFn))

def parameter : Argument → Option Param
  | .limit n => some (.finite n)
  | .callable .identity none => some .identity
  | .callable .wrap none => some .wrap
  | .callable (.constant (.flag true)) none => some .truth
  | _ => none

def start (ops : Hooks Cell) (h : Memory) (i : ObjectId) (a : Apply) :
    Option (Bound × ObjectId × Memory) := do
  guard (access h i (key a.method.label) (.object a.method.id))
  let p ← parameter a.arg
  guard (IteratorGuest.supports a.method p)
  let (v,t) := argument h p
  let b := Bound.mk ⟨a.method,p⟩ v i
  let (j,u) ← enter ops .main .direct b t i
  return (b,j,u)

def Started (ops : Hooks Cell) (h : Memory) (i : ObjectId) (a : Apply) (b : Bound)
    (j : ObjectId) (u : Memory) :=
  Read h i (key a.method.label) (.object a.method.id) ∧
    ∃ p v t, parameter a.arg = some p ∧ IteratorGuest.supports a.method p = true ∧
      argument h p = (v,t) ∧ b = ⟨⟨a.method,p⟩,v,i⟩ ∧ Enter ops .main .direct b t i j u

theorem started {ops h i a b j u} (ok : start ops h i a = some (b,j,u)) :
    Started ops h i a b j u := by
  obtain ⟨_,seen,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,parsed,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,allowed,more⟩ := Assign.bind_some_iff.mp more
  cases arg : argument h p with
  | mk v t =>
    rw [arg] at more
    obtain ⟨⟨k,s⟩,run,done⟩ := Assign.bind_some_iff.mp more
    cases done
    exact ⟨read (guarded seen),p,v,t,parsed,guarded allowed,arg,rfl,entered run⟩

def trial (ops : Hooks Cell) (h : Memory) (i : ObjectId) (a : Apply) (g : IteratorFrom.ObjectResult) :
    Option Memory := do
  let (b,j,u) ← start ops h i a
  IteratorGuest.direct .main (IteratorGuest.hooks ops b) u j g

def Tried (ops : Hooks Cell) (h : Memory) (i : ObjectId) (a : Apply) (g : IteratorFrom.ObjectResult)
    (t : Memory) :=
  ∃ b j u, Started ops h i a b j u ∧ IteratorGuest.Direct .main (IteratorGuest.hooks ops b) u j g t

theorem tried {ops h i a g t} (ok : trial ops h i a g = some t) : Tried ops h i a g t := by
  obtain ⟨⟨b,j,u⟩,made,ran⟩ := Assign.bind_some_iff.mp ok
  exact ⟨b,j,u,started made,IteratorGuest.direct_ok ran⟩

end JsProof.Test262.IteratorRows
