import ObjectRegExpOffset
import Test262RegExpCursor

/-! For each assignment evaluate the actual completion, its value or
capture observation and the following lastIndex read. Rows share one
literal and the entire evolving heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpOffset
open Objects
open Values (Datum Text)
open StringScripts (World)
open RegExpExecArguments (read Saw saw)
open RegExpCursor (Context Method argument invoke Invoked invoked prepare Prepared prepared)

inductive Expected where
  | truth (positive : Bool)
  | indexed (index : Nat) (value : Datum)
  | same (value : Datum)
  deriving Lean.ToExpr

structure Row where
  position : Datum
  method : Method
  input : Text
  answer : Expected
  nextIndex : Datum
  deriving Lean.ToExpr

structure Program where
  source : RegExpSyntax.Literal
  rows : List Row
  deriving Lean.ToExpr

def negated (v : Objects.Value) := !Properties.truthy v

def observe (h : World) : Objects.Value → Expected → Bool
  | v,.truth false => negated v
  | v,.truth true => !negated v
  | .object i,.indexed n d => read h i (Assign.indexKey n) d
  | .primitive d,.same want => Harness.same d want
  | _,_ => false

inductive Observed (h : World) : Objects.Value → Expected → Prop where
  | truth : Properties.truthy v = b → Observed h v (.truth b)
  | indexed : Saw h i (Assign.indexKey n) d → Observed h (.object i) (.indexed n d)
  | same : Harness.same d want = true → Observed h (.primitive d) (.same want)

theorem observed (ok : observe h v expected = true) : Observed h v expected := by
  unfold observe at ok
  split at ok
  · apply Observed.truth
    unfold negated at ok
    cases eq : Properties.truthy v with
    | false => rfl
    | true => rw [eq] at ok;cases ok
  · rw [negated,Bool.not_not] at ok
    exact .truth ok
  · exact .indexed (saw ok)
  · exact .same ok
  · cases ok

def step (c : Context) (h : World) (x : Row) : Option World := do
  let u ← prepare h c.id (.given x.position)
  let (.normal v,t) ← invoke c x.method u (argument x.input) | none
  if observe t v x.answer && read t c.id RegExpExec.lastKey x.nextIndex then some t
  else none

def Checked (c : Context) (h : World) (x : Row) (t : World) :=
  ∃ u v, Prepared h c.id (.given x.position) u ∧
    Invoked c x.method u (argument x.input) (.normal v,t) ∧
    Observed t v x.answer ∧ Saw t c.id RegExpExec.lastKey x.nextIndex

theorem checked (ok : step c h x = some t) : Checked c h x t := by
  obtain ⟨u,write,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨result,w⟩,call,done⟩ := Assign.bind_some_iff.mp rest
  cases result with
  | typeError | throwValue => cases done
  | normal v =>
    dsimp only at done
    split at done
    next yes =>
      cases done
      obtain ⟨value,offset⟩ := Bool.and_eq_true_iff.mp yes
      exact ⟨u,v,prepared write,invoked call,observed value,saw offset⟩
    next => cases done

def execute (c : Context) : World → List Row → Option World
  | h,[] => some h
  | h,x :: xs => do
    let t ← step c h x
    execute c t xs

inductive Executed (c : Context) : World → List Row → World → Prop where
  | nil : Executed c h [] h
  | cons : Checked c h x t → Executed c t xs w → Executed c h (x :: xs) w

theorem executed (ok : execute c h xs = some w) : Executed c h xs w := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    rw [execute] at ok
    obtain ⟨t,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (checked one) (ih rest)

def start (p : Program) := RegExpCursor.create p.source RegExpCursor.initial
def check (p : Program) := (execute (start p).1 (start p).2 p.rows).isSome
def Verified (p : Program) := ∃ w, Executed (start p).1 (start p).2 p.rows w

theorem verified (ok : check p = true) : Verified p := by
  cases hit : execute (start p).1 (start p).2 p.rows with
  | none => rw [check,hit] at ok;cases ok
  | some w => exact ⟨w,executed hit⟩

end JsProof.Test262.RegExpOffset
