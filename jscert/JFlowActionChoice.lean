import JFlowActionOperators

/-!
Only the selected subexpression can change bindings, throw or impose
a call obligation. Comma discards the value while retaining the writes.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Effects
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula
open Frames Integers Bindings

variable {A B C D : Type} {m : Module} {s t : World} {keys : List String}
  {rights : Rights} {f : InputsByName} {cs : Contracts} {key : String}
  {a b c e : Flow.Expr} {p : Action B} {q : Action D}
  {emit : A → B} {send : C → D} {xs : Journal.Log} {op : Binary}

variable {emitValue : A → Val}

def comma (left : Predicate m keys rights a)
    (right : Checked m keys rights emitValue (eval m b)) :
    Checked m keys rights emitValue (eval m (.comma a b)) := by
  apply (left.bind (fun _ => eval m b) (fun _ => right)).change
  intro cs s f out t frame
  rw [eval,evaluate,Runs.force_bind_iff]
  rfl

def conditional (test : Predicate m keys rights c)
    (yes : Checked m keys rights emitValue (eval m a))
    (no : Checked m keys rights emitValue (eval m b)) :
    Checked m keys rights emitValue (eval m (.choose c a b)) := by
  let k := fun v => force m (if Flow.truth v then evaluate m a else evaluate m b)
  let arm : ∀ v, Checked m keys rights emitValue (k v) := by
    intro v
    unfold k
    cases Flow.truth v
    · exact no
    · exact yes
  apply (test.bind k arm).change
  intro cs s f out t frame
  rw [eval,evaluate,Runs.force_bind_iff]
  rfl

def either {choose : Val → Bool}
    (rule : ∀ v, shortCircuit op v = some (choose v))
    (left : Checked m keys rights emitValue (eval m a))
    (right : Checked m keys rights emitValue (eval m b)) :
    Checked m keys rights emitValue (eval m (.binary op a b)) := by
  apply (left.bind (fun v => Flow.combine m op v (eval m b)) ?_).change
  · intro cs s f out t frame
    rw [eval,evaluate,Runs.force_bind_iff]
    rfl
  intro x
  rw [Flow.combine,rule]
  cases choose (emitValue x) with
  | false => exact constant x
  | true => exact right

def andThen (left : Checked m keys rights emitValue (eval m a))
    (right : Checked m keys rights emitValue (eval m b)) :
    Checked m keys rights emitValue (eval m (.binary .andOp a b)) :=
  either (choose:=Flow.truth) (fun _ => rfl) left right

def orElseValue (left : Checked m keys rights emitValue (eval m a))
    (right : Checked m keys rights emitValue (eval m b)) :
    Checked m keys rights emitValue (eval m (.binary .orOp a b)) :=
  either (choose:=fun v => !Flow.truth v) (fun _ => rfl) left right

def coalesce (left : Checked m keys rights emitValue (eval m a))
    (right : Checked m keys rights emitValue (eval m b)) :
    Checked m keys rights emitValue (eval m (.binary .coalesce a b)) :=
  either (choose:=Flow.nullish) (fun _ => rfl) left right

theorem skipped {x : A} (left : Checked m keys rights emitValue (eval m a))
    (scope : Scope m s keys f rights) (ok : left.needs cs s.heap f)
    (first : (left.compute f).result = .ok x)
    (stop : shortCircuit op (emitValue x) = some false) (b : Flow.Expr) :
    Runs (guarded m cs) (eval m (.binary op a b)) s (.ok (emitValue x))
      (Journal.run s (left.compute f).log) := by
  have ran := left.runs ok scope
  rw [Record.exit,first] at ran
  rw [eval,evaluate,Runs.force_bind_iff]
  apply ran.thenDo
  rw [Flow.combine,stop]
  exact .done

end JsProof.JSCert.FlowBridge.Effects
