import Test262StringLoanRead
import Test262StringAbruptCall

/-! A borrowed position or search method. Coercion may use functions
supplied by the Script. The next call uses the final heap of the first
one. A true strict inequality skips every remaining operand of ||. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringBorrowed
open Objects
open Values (Datum)
open StringScripts (World)
open StringCalls (Method Room hasRoom lastMethod)
open StringCoercion (Frame Call)
open StringLoan (Guard)
open StringAbrupt (site)
open StringSplitOrder (ops)

def evaluate (m : Method) : StringLoan.Evaluator := fun f c => do
  let ⟨.normal value,t,events⟩ ← StringAbrupt.execute m c f | none
  if m = lastMethod then
    if hasRoom events then return (value,t) else none
  else return (value,t)

def Answer (m : Method) (f : Frame) (c : Call) (value : Datum) (u : World) :=
  ∃ r vs h events, StringCoercion.Ready (site m) f.heap c r vs h ∧
    Strings.Executes (ops f.methods) h (m.plan r vs) ⟨.normal value,u,events⟩ ∧
    Strings.Effects (ops f.methods) h events (.normal value) u ∧
    (m = lastMethod → Room events)

theorem correct (m : Method) : StringLoan.Correct (evaluate m) (Answer m) := by
  intro f c d u ok
  obtain ⟨out,call,done⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨r,vs,h⟩,args,ran⟩ := Assign.bind_some_iff.mp call
  split at done
  next value t events =>
    have trace := Strings.run_iff.mp ran
    have effects := Strings.effects trace
    have ready := StringCoercion.ready args
    split at done
    next =>
      split at done
      next room =>
        cases done
        exact ⟨r,vs,h,events,ready,trace,effects,fun _ => StringCalls.has_room room⟩
      next => cases done
    next other =>
      cases done
      exact ⟨r,vs,h,events,ready,trace,effects,fun eq => False.elim (other eq)⟩
  next => cases done

theorem short_circuit {eval : StringLoan.Evaluator} {f : Frame} {g : Guard}
    (left : eval f g.call = some (d,t)) (diff : Harness.strict d g.expected = false)
    (rest : List Guard) : StringLoan.guards eval f (g :: rest) = none := by
  rw [StringLoan.guards,left]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [diff]
  rfl

theorem continues {eval : StringLoan.Evaluator} {f : Frame} {g : Guard}
    (left : eval f g.call = some (d,t)) (eq : Harness.strict d g.expected = true)
    (rest : List Guard) :
    StringLoan.guards eval f (g :: rest) =
      StringLoan.guards eval ⟨t,f.methods⟩ rest := by
  rw [StringLoan.guards,left]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [eq]
  rfl

theorem disjunction {f : Frame} {g k : Guard}
    (ok : StringLoan.Skipped (Answer m) f [g,k] u) :
    ∃ d t e, Answer m f g.call d t ∧ Answer m ⟨t,f.methods⟩ k.call e u ∧
      (!Harness.strict d g.expected || !Harness.strict e k.expected) = false := by
  cases ok with
  | step left a next =>
    cases next with
    | step right b finalStep =>
      cases finalStep
      exact ⟨_,_,_,left,right,by rw [a,b];rfl⟩

structure Program where
  method : Method
  guards : StringLoan.Program
  deriving Lean.ToExpr

def check (p : Program) :=
  (StringLoan.run (site p.method) StringCalls.initial (evaluate p.method) p.guards).isSome

def Verified (p : Program) :=
  let m := p.method
  Properties.Method.mk ["String","prototype"] m.name m.name m.arity ∈ Properties.standard "String" ∧
  StringLoan.Checked (site m) StringCalls.initial (Answer m) p.guards

theorem verified {p : Program} (ok : check p = true) : Verified p :=
  ⟨StringCalls.specified _,StringLoan.checked (correct p.method) ok⟩

end JsProof.Test262.StringBorrowed
