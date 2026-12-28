import Test262RegExpModifierTest

/-! Scripts consist of independent receiver bindings with test and
flag queries grouped by the current binding. Prior heap contents
persist across bindings. A standalone expression has no queries
and still requires successful allocation and compilation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpModifier
open Objects
open StringFlags (Realm)

structure Case where
  source : Source
  queries : List Query
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Program := List Case

def execute : Realm → Program → Option Realm
  | r,[] => some r
  | r,c :: cs => do
    let (p,i,u) ← createRx r c.source
    let h ← tests p i u.heap c.queries
    execute {u with heap := h} cs

inductive Ran : Realm → Program → Realm → Prop where
  | done : Ran r [] r
  | next {c : Case} : Entered r c.source p i u → Tested u.scope p i u.heap c.queries h →
      Ran {u with heap := h} cs t → Ran r (c :: cs) t

theorem executed (ok : execute r cs = some t) : Ran r cs t := by
  induction cs generalizing r with
  | nil => cases ok;exact .done
  | cons c cs ih =>
    obtain ⟨⟨p,i,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨h,calls,tail⟩ := Assign.bind_some_iff.mp rest
    have entry := entered made
    exact .next entry (tested entry.flags calls) (ih tail)

theorem continue_after (ok : execute r cs = some t) (tail : Program) :
    execute r (cs ++ tail) = execute t tail := by
  induction cs generalizing r with
  | nil => cases ok;rfl
  | cons c cs ih =>
    obtain ⟨⟨p,i,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨h,calls,done⟩ := Assign.bind_some_iff.mp rest
    rw [List.cons_append,execute,made]
    dsimp only [Bind.bind,Option.bind]
    rw [calls]
    exact ih done

def initial : Realm := ⟨RegExpOperand.initial,{}⟩
def check (p : Program) := (execute initial p).isSome
def Verified (p : Program) := ∃ t, Ran initial p t

theorem verified (ok : check p = true) : Verified p := by
  cases hit : execute initial p with
  | none => rw [check,hit] at ok;cases ok
  | some r => exact ⟨r,executed hit⟩

end JsProof.Test262.RegExpModifier
