import Test262IteratorInputs
import ObjectArrayJoinTrace
import Test262NumberText
import Test262CompoundNumbers

/-! Callback semantics for closed iterators over numeric arrays.
The only observable state of the local log is its sequence of pushed
values and the final join. Each pushed value is retained in the same
heap as the backing iterator, in reverse insertion order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorEager
open Objects Values
open GeneratorMeta (V)
open IteratorTrace (Cell Memory Response data setLocal stuck)
open IteratorInputs (callback ordinary)
open Assignment.Closing (Hooks)
open JsProof.Test262.Compound.ArithmeticNumber (remainder sum)

inductive FunctionBody where
  | identity
  | modulo (divisor matchValue : Nat) (logText : Bool)
  | push
  | keep
  | add
  | wrap
  deriving Repr, Lean.ToExpr

def toText : V → Option Text
  | .primitive (.number n) => NumberText.render n
  | .primitive (.text t) => some t
  | _ => none

def words (h : Memory) : Option (List Text) :=
  (data h).locals.reverse.mapM (fun e => toText e.2.2)

def join (h : Memory) (sep : Text) : Option Text := do
  let vs ← words h
  let out := ArrayJoin.render sep 0 [] vs
  guard (decide (out.length ≤ 9007199254740991))
  return out

theorem joined {h sep text} (ok : join h sep = some text) :
    ∃ vs, words h = some vs ∧ ArrayJoin.render sep 0 [] vs = text ∧
      text.length ≤ 9007199254740991 := by
  obtain ⟨vs,values,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,size,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨vs,values,rfl,of_decide_eq_true (GeneratorMeta.guarded size)⟩

def push (h : Memory) (v : V) : Memory := setLocal h "" false v

theorem pushed (h : Memory) (v : V) :
    (data (push h v)).locals = ("",false,v) :: (data h).locals := rfl

def template (a b : V) : Option Text := do
  let first ← toText a
  let second ← toText b
  let result := [40] ++ first ++ [43] ++ second ++ [41]
  guard (result.length ≤ 9007199254740991)
  return result

def response (h : Memory) : FunctionBody → List V → Option Response
  | .identity,[x,_] => some (.normal x,h)
  | .modulo n k save,[.primitive (.number x),_] => do
    let t ← if save then do
        let s ← NumberText.render x
        some (push h (.primitive (.text s)))
      else some h
    let r ← remainder x (.ofNat n)
    return (.normal (.primitive (.flag (r.strictEqual (.ofNat k)))),t)
  | .push,[v,_] =>
    let t := push h v
    some (.normal (.primitive (.number (.ofNat (data t).locals.length))),t)
  | .keep,[a,_,_] => some (.normal a,h)
  | .add,[.primitive (.number a),.primitive (.number b),_] => do
    return (.normal (.primitive (.number (← sum a b))),h)
  | .wrap,[a,b,_] => do
    return (.normal (.primitive (.text (← template a b))),h)
  | _,_ => none

def call (f : FunctionBody) : Calls Cell := fun id self args h =>
  if id = callback then
    if self = .undef then (response h f args).getD (stuck h) else stuck h
  else IteratorStream.call ordinary id self args h

def hooks (f : FunctionBody) : Hooks Cell :=
  ⟨call f,fun h i => decide (i = callback) || IteratorStream.callable ordinary h i⟩

def context (f : FunctionBody) := {IteratorInputs.context with hooks := hooks f}

theorem callback_called {f h args v t}
    (ok : call f callback .undef args h = (.normal v,t)) :
    response h f args = some (.normal v,t) := by
  rw [call,ite_eq_left rfl,ite_eq_left rfl] at ok
  cases got : response h f args with
  | none => rw [got] at ok; cases ok
  | some y => rw [got] at ok; exact congrArg some ok

theorem numeric_predicate {h n k x i v t}
    (ok : response h (.modulo n k true) [.primitive (.number x),i] = some (.normal v,t)) :
    ∃ s r, NumberText.render x = some s ∧ remainder x (.ofNat n) = some r ∧
      v = .primitive (.flag (r.strictEqual (.ofNat k))) ∧ t = push h (.primitive (.text s)) := by
  rw [response] at ok
  simp only [ite_true] at ok
  cases text : NumberText.render x with
  | none => rw [text] at ok;cases ok
  | some s =>
    cases rem : remainder x (.ofNat n) with
    | none => rw [text,rem] at ok;cases ok
    | some r =>
      rw [text,rem] at ok
      cases ok
      exact ⟨s,r,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.IteratorEager
