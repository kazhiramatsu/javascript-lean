import Test262RegExpDotArray

/-! A successful loop has two separate lexical bindings. Both checks
use the same body and each binding is selected by the identity read
from the array iterator. The proof explicitly threads all intermediate
heaps through the next iterator request. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpDot
open Objects
open Objects.Iteration
open Indexed (Step plain)
open ArrayBody (Walk active finished)
open StringScripts (State)

structure Program where
  first : Literal
  second : Literal
  body : List Query
  deriving Lean.ToExpr

def action (p : Program) : ArrayBody.Action State := fun v h =>
  if v = .object a then checks p.first a h p.body else
  if v = .object b then checks p.second b h p.body else none

def run (p : Program) :=
  ArrayBody.drain layout (action p) items (start p.first p.second)

structure Observed (p : Program) (z : Indexed.World State) : Prop where
  iterated : Walk layout (action p) items (start p.first p.second) z
  stages : ∃ j t h k v u last,
    Step (plain layout) (start p.first p.second) (j,t) ∧ active t j (.object a) ∧
    Checks p.first a t.heap p.body h ∧
    Step (plain layout) {t with heap := h} (k,v) ∧ active v k (.object b) ∧
    Checks p.second b v.heap p.body u ∧
    Step (plain layout) {v with heap := u} (last,z) ∧ finished z last
  exhausted : z.cursor.source = none

theorem observed (ok : run p = some z) : Observed p z := by
  have walk := ArrayBody.drained ok
  refine ⟨walk,?_,walk.exhausted⟩
  unfold items at walk
  cases walk with
  | next first fst ran more =>
    rw [action,ite_eq_left rfl] at ran
    cases more with
    | next second snd checked done =>
      have no : Objects.Value.object b ≠ .object a :=
        fun eq => (installed p.first p.second).distinct (Objects.Value.object.inj eq.symm)
      rw [action,ite_eq_right no,ite_eq_left rfl] at checked
      cases done with
      | done final stop =>
        exact ⟨_,_,_,_,_,_,_,first,fst,checks_ok ran,second,snd,checks_ok checked,final,stop⟩

def check (p : Program) := (run p).isSome
def Verified (p : Program) := Installed p.first p.second ∧ ∃ z, Observed p z

theorem verified (ok : check p = true) : Verified p := by
  cases hit : run p with
  | none => rw [check,hit] at ok;cases ok
  | some z => exact ⟨installed ..,z,observed hit⟩

end JsProof.Test262.RegExpDot
