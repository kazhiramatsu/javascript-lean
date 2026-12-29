import Test262IteratorLazyCalls

/-! Exact constructor comparison, before and after field observations,
and the distinction between creating a helper and resuming it. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorLazy
open Objects
open IteratorTrace (Cell Memory Response)
open IteratorClosure (Field inspect Inspected)
open IteratorPlan (Apply staticRead static_get)
open IteratorConsumer (beginHelper Began resume Resumed)
open IteratorProxyValue (customId)
open GeneratorMeta (V key guarded)

structure Trial where
  body : Failure
  field : Field
  before : Bool
  custom : Bool
  after : Bool
  deriving Repr, Lean.ToExpr

def checkError (custom : Bool) : Response → Bool
  | (.typeError,_) => !custom
  | (.throwValue (.object id),t) =>
    custom && decide (staticRead t id (key "constructor") = some (.object customId))
  | _ => false

def ErrorIs (ops : Calls Cell) (custom : Bool) : Response → Prop
  | (.typeError,_) => custom = false
  | (.throwValue (.object id),t) =>
    custom = true ∧ Get ops t id (key "constructor") (.object id) t.nodes.length
      (.normal (.object customId),t)
  | _ => False

theorem error_is {custom out} (ok : checkError custom out = true) (ops : Calls Cell) :
    ErrorIs ops custom out := by
  obtain ⟨tag,t⟩ := out
  cases tag with
  | typeError => rw [checkError,Bool.not_eq_true'] at ok; exact ok
  | throwValue v =>
    cases v with
    | object j =>
      obtain ⟨yes,hit⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨yes,static_get (of_decide_eq_true hit) ops⟩
    | _ => cases ok
  | _ => cases ok

def run (s : Source) (q : Trial) (h : Memory) (a : Apply) (args : List V) : Option Memory := do
  let (i,t) ← receiver h (some q.field) s
  let c := context i q.body q.field
  guard (inspect t i (some q.before))
  let arg ← argument a.arg
  let (j,u) ← beginHelper c a.method t i arg
  let out ← resume c.hooks u j .next args
  guard (checkError q.custom out)
  guard (inspect out.2 i (some q.after))
  return out.2

def Observed (s : Source) (q : Trial) (h : Memory) (a : Apply) (args : List V) (z : Memory) :=
  ∃ i t arg j u tag,
    let c := context i q.body q.field
    Received h (some q.field) s i t ∧
    Inspected c.hooks.call t i (some q.before) ∧
    argument a.arg = some arg ∧ Began c a.method t i arg j u ∧
    resume c.hooks u j .next args = some (tag,z) ∧
    Resumed c.hooks u j .next (tag,z) ∧ ErrorIs c.hooks.call q.custom (tag,z) ∧
    Inspected c.hooks.call z i (some q.after)

theorem observed {s q h a args z} (ok : run s q h a args = some z) :
    Observed s q h a args z := by
  obtain ⟨⟨i,t⟩,recvd,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,before,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨arg,selected,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨j,u⟩,called,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨tag,w⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,caught,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,after,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨i,t,arg,j,u,tag,received recvd,IteratorClosure.inspected (guarded before) _,
    selected,IteratorConsumer.began called,ran,IteratorConsumer.resumed ran,
    error_is (guarded caught) _,IteratorClosure.inspected (guarded after) _⟩

theorem all_arguments {s q h a z} (ok : run s q h a [] = some z) (args : List V) :
    Observed s q h a args z := observed (show run s q h a args = some z from ok)

end JsProof.Test262.IteratorLazy
