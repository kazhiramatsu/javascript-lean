import Test262SmStrictWritesOperation

/-!
Independently compute the expected completion and full receiver from the original descriptor. A read-only prefix update returns the computed number in loose code while leaving the stored property unchanged. Strict failure preempts either expression result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictWrites
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Model Verified)
open Objects.Update (Operation)

open JsProof.Test262.Compound.ArithmeticNumber (sum)

abbrev Snapshot := Objects.Completion V × Object

def report (strict success : Bool) (v : V) : Objects.Completion V :=
  if strict && !success then .typeError else .normal v

def changed (o : Object) (k : Key) (w e c : Bool) (next : V) :=
  if w then o.put k (.data next true e c) else o

def predict (strict : Bool) (action : Kind) (o : Object) (k : Key) : Option Snapshot := do
  let some (.data old w e c) := o.own k | none
  match action with
  | .delete =>
    pure (report strict c (flag c),if c then o.erase k else o)
  | .assignment n again =>
    let value := num n
    pure (report strict w (if again && !w then old else value),changed o k w e c value)
  | .update op =>
    let .primitive (.number _) := old | none
    let next ← Objects.Update.adjust sum op.dir old
    pure (report strict w (op.returned old next),changed o k w e c next)

theorem silent {o k v e c} (hit : Object.own o k = some (.data v false e c))
    (n : Nat) (again : Bool) :
    predict false (.assignment n again) o k =
      some (.normal (if again then v else num n),o) ∧
    predict true (.assignment n again) o k = some (.typeError,o) := by
  unfold predict
  rw [hit]
  cases again <;> exact ⟨rfl,rfl⟩

theorem denied_update {o k n e c next} {op : Operation}
    (hit : Object.own o k = some (.data (.primitive (.number n)) false e c))
    (step : Objects.Update.adjust sum op.dir (.primitive (.number n)) = some next) :
    predict false (.update op) o k =
      some (.normal (op.returned (.primitive (.number n)) next),o) ∧
    predict true (.update op) o k = some (.typeError,o) := by
  unfold predict
  rw [hit]
  exact ⟨repack step rfl,repack step rfl⟩

theorem undeletable {o k v w e} (hit : Object.own o k = some (.data v w e false)) :
    predict false .delete o k = some (.normal (flag false),o) ∧
    predict true .delete o k = some (.typeError,o) := by
  unfold predict
  rw [hit]
  exact ⟨rfl,rfl⟩

def matchesImage (q : Query) (h : Store) (out : Outcome Unit V) : Option Unit := do
  let (.normal k,_) ← Objects.Compound.Property.key props h q.access.raw | none
  let o ← objectFor q.base h
  let next ← predict q.strict q.kind o k
  let actual ← out.2.node receiver
  guard (decide (next = (out.1,actual)))

def Image (q : Query) (h : Store) (out : Outcome Unit V) :=
  ∃ k s o actual, Objects.Compound.Property.key props h q.access.raw = some (.normal k,s) ∧
    objectFor q.base h = some o ∧ out.2.node receiver = some actual ∧
    predict q.strict q.kind o k = some (out.1,actual)

theorem image {q h out} (ok : matchesImage q h out = some ()) : Image q h out := by
  obtain ⟨⟨c,s⟩,prop,ok⟩ := unpack ok
  cases c with
  | normal k =>
    obtain ⟨o,prior,ok⟩ := unpack ok
    obtain ⟨next,expected,ok⟩ := unpack ok
    obtain ⟨actual,node,ok⟩ := unpack ok
    exact ⟨k,s,o,actual,prop,prior,node,expected.trans (congrArg some (of_decide_eq_true (guarded ok)))⟩
  | _ => cases ok

end JsProof.Test262.SmStrictWrites
