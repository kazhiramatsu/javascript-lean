import Test262RegExpArrayTailInput
import Test262RegExpOffset

/-! A successful exec followed by its full result-array checks and an
optional second call. There is no lastIndex reassignment between calls.
The second call receives the preceding assertion heap unchanged. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArrayTail
open Objects
open Values (Datum Text)
open StringScripts (World)
open RegExpCursor (Context Method invoke Invoked invoked argument)
open RegExpExecArguments (read Saw saw)
open RegExpOffset (observe Observed observed)

structure Tail where
  method : Method
  input : Text
  result : RegExpOffset.Expected
  index : Datum
  deriving Lean.ToExpr

structure Program where
  source : RegExpSyntax.Literal
  arg : RegExpOperand.Operand
  expected : Expected
  tail : Option Tail
  deriving Lean.ToExpr

def finish (c : Context) (h : World) : Option Tail → Option World
  | none => some h
  | some q => do
    let (.normal v,t) ← invoke c q.method h (argument q.input) | none
    if observe t v q.result && read t c.id RegExpExec.lastKey q.index then some t
    else none

def Finished (c : Context) (h : World) (tail : Option Tail) (t : World) : Prop :=
  match tail with
  | none => h = t
  | some q => ∃ v, Invoked c q.method h (argument q.input) (.normal v,t) ∧
      Observed t v q.result ∧ Saw t c.id RegExpExec.lastKey q.index

theorem finished (ok : finish c h tail = some t) : Finished c h tail t := by
  cases tail with
  | none => exact Option.some.inj ok
  | some q =>
    rw [finish] at ok
    obtain ⟨⟨result,w⟩,call,done⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | typeError | throwValue => cases done
    | normal v =>
      dsimp only at done
      split at done
      next yes =>
        cases done
        obtain ⟨value,index⟩ := Bool.and_eq_true_iff.mp yes
        exact ⟨v,invoked call,observed value,saw index⟩
      next => cases done

def start (p : Program) := RegExpCursor.create p.source initial

def execute (p : Program) : Option World := do
  let (c,h) := start p
  let (.normal (.object i),t) ← invoke c .exec h p.arg.eval | none
  let (a,u) ← make t p.expected
  if RegExpArray.inspect u ⟨i,a⟩ p.expected.entries.length p.expected.brand then
    finish c u p.tail
  else none

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  let (c,h) := start p
  ∃ i t a u w, Invoked c .exec h p.arg.eval (.normal (.object i),t) ∧
    Made t p.expected a u ∧
    RegExpArray.Observed u ⟨i,a⟩ p.expected.entries.length p.expected.brand ∧
    Finished c u p.tail w

theorem verified (ok : check p = true) : Verified p := by
  cases ran : execute p with
  | none => rw [check,ran] at ok;cases ok
  | some w =>
    unfold execute at ran
    dsimp only at ran
    obtain ⟨⟨result,t⟩,call,rest⟩ := Assign.bind_some_iff.mp ran
    cases result with
    | typeError | throwValue => cases rest
    | normal v =>
      cases v with
      | symbol | primitive => cases rest
      | object i =>
        obtain ⟨⟨a,u⟩,build,done⟩ := Assign.bind_some_iff.mp rest
        dsimp only at done
        split at done
        next yes =>
          exact ⟨i,t,a,u,w,invoked call,made build,RegExpArray.observed yes,finished done⟩
        next => cases done

end JsProof.Test262.RegExpArrayTail
