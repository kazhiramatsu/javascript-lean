import Test262StringRawCall

/-! Closed declarations and result assignments. Every statement
receives the heap from its predecessor, including the effects of a
call whose exception was checked by assert.throws. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringRaw
open Objects
open Values (Text)
open StringScripts (World)
open StringCalls (remember)

inductive Statement where
  | bind (name : String) (value : Template)
  | check (call : Call) (want : StringCodes.Expected)
  | save (name : String) (call : Call) (want : Text)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def step (h : World) : Statement → Option World
  | .bind name x => do
    let (v,t) ← template h x
    return remember name v t
  | .check c want => assertion h c want
  | .save name c want => do
    let (.normal s,t) ← invoke h c | none
    let u := remember name (.primitive (.text s)) t
    if u.extra.read name = some (.primitive (.text want)) then some u else none

inductive Step (h : World) : Statement → World → Prop where
  | bind : Evaluated h x v u → Step h (.bind name x) (remember name v u)
  | check : Observed h c want t → Step h (.check c want) t
  | save : Invoked h c (.normal want,t) →
    (remember name (.primitive (.text want)) t).extra.read name = some (.primitive (.text want)) →
    Step h (.save name c want) (remember name (.primitive (.text want)) t)

theorem remembered (name : String) (v : Objects.Value) (h : World) :
    (remember name v h).extra.read name = some v := by
  rw [StringScripts.State.read,StringScripts.State.binding]
  dsimp only [remember]
  rw [List.find?_cons,show (name == name) = true from decide_eq_true rfl]
  rfl

theorem stepped (ok : step h stmt = some t) : Step h stmt t := by
  cases stmt with
  | bind =>
    obtain ⟨⟨v,u⟩,init,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .bind (evaluated init)
  | check => exact .check (observed ok)
  | save name c want =>
    obtain ⟨⟨r,u⟩,first,done⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | normal s =>
      dsimp only at done
      rw [remembered] at done
      split at done
      next eq =>
        cases eq
        cases done
        exact .save (invoked first) (remembered _ _ _)
      next => cases done
    | _ => cases done

def run (h : World) : Program → Option World
  | [] => some h
  | x :: xs => do
    let t ← step h x
    run t xs

inductive Ran : World → Program → World → Prop where
  | done : Ran h [] h
  | more : Step h x t → Ran t xs u → Ran h (x :: xs) u

theorem ran (ok : run h xs = some t) : Ran h xs t := by
  induction xs generalizing h with
  | nil => cases ok; exact .done
  | cons x xs ih =>
    obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .more (stepped first) (ih rest)

def check (p : Program) := (run initial p).isSome
def Verified (p : Program) := ∃ t, Ran initial p t

theorem verified (ok : check p = true) : Verified p := by
  cases e : run initial p with
  | none => rw [check,e] at ok; cases ok
  | some t => exact ⟨t,ran e⟩

end JsProof.Test262.StringRaw
