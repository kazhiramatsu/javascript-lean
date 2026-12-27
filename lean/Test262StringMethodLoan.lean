import Test262StringCallArgument

/-! Borrowing a selected String method. The projected Realm supplies
the method's String.prototype key and function object. A transfer reads
the source property before the ordinary write. Subsequent lookup uses
the base as Receiver even if it is an unboxed primitive. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringMethodLoan
open Objects
open StringScripts (getter State World)
open StringCalls (Target origin)

structure Site where
  key : Key
  id : ObjectId

def Site.value (m : Site) := Objects.Value.object m.id

def Site.lookup (m : Site) (h : World) (r : Objects.Value) :
    Option (Outcome State Objects.Value) := do
  let i ← match r with
    | .object i => some i
    | _ => StringScripts.wrapperPrototype r
  Objects.get getter h i m.key r 3

inductive Resolved (m : Site) (h : World) : Objects.Value → World → Prop where
  | object : Get getter h i m.key (.object i) 3 (.normal m.value,t) →
      Resolved m h (.object i) t
  | primitive : StringScripts.wrapperPrototype v = some i →
      Get getter h i m.key v 3 (.normal m.value,t) → Resolved m h v t

theorem resolved {m : Site} (ok : m.lookup h v = some (.normal m.value,t)) :
    Resolved m h v t := by
  cases v with
  | object => exact .object (get_iff.mpr ok)
  | symbol => exact .primitive (i := 19) rfl (get_iff.mpr ok)
  | primitive =>
    obtain ⟨i,base,hit⟩ := Assign.bind_some_iff.mp ok
    exact .primitive base (get_iff.mpr hit)

def transfer (m : Site) (h : World) (dest : Target) : Option World := do
  let i ← dest.base h
  let (.normal fn,t) ← m.lookup h (.object origin) | none
  if fn = m.value then
    let (.normal true,u) ← Objects.set getter t i m.key fn (.object i) 3 | none
    return u
  else none

def Transferred (m : Site) (h : World) (dest : Target) (u : World) :=
  ∃ i t, dest.base h = some i ∧
    Get getter h origin m.key (.object origin) 3 (.normal m.value,t) ∧
    Objects.Set getter t i m.key m.value (.object i) 3 (.normal true,u)

theorem transferred (ok : transfer m h dest = some u) : Transferred m h dest u := by
  obtain ⟨i,base,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨out,hit,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next fn t =>
    split at rest
    next eq =>
      subst fn
      obtain ⟨result,write,finish⟩ := Assign.bind_some_iff.mp rest
      split at finish
      next => cases finish;exact ⟨i,t,base,get_iff.mpr hit,set_iff.mpr write⟩
      next => cases finish
    next => cases rest
  next => cases rest

end JsProof.Test262.StringMethodLoan
