import Test262HarnessSelfThrows

/-!
Catch only the error actually thrown. Recover the inherited constructor
and any diagnostic substring from the post-throw heap, and restore the
lexical chain before the final branch.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessSelf
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack)
open TryCatch (World Action Handler fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

inductive Target where
  | error | stringify | thrower | sentinel
  deriving Lean.ToExpr

def Target.lookup (strict : Bool) (s : World) : Target → Option V
  | .error => fetch strict "Test262Error" s
  | .stringify => do
    let c ← fetch strict "Test262Error" s
    property s (← property s c "prototype") "toString"
  | .thrower => do property s (← fetch strict "Test262Error" s) "thrower"
  | .sentinel => fetch strict "$DONOTEVALUATE" s

inductive Call where
  | assertion (op : Operation) (x y : Atom)
  | throwsTest (c : Throws)
  | functionTest (p : Target)
  deriving Lean.ToExpr

def Call.run (strict : Bool) : Call → Action
  | .assertion op x y => HarnessSelf.assertion strict op x y
  | .throwsTest c => c.run strict
  | .functionTest p => fun s => do
    let v ← p.lookup strict s
    compare .truth (flag (callable v)) .undef s

/-- StringIndexOf for the two code units "-" then "0". The only
observation is whether the search returned -1. -/
def minusZero : Text → Option Nat
  | [] => none
  | x::xs =>
    if x = 45 ∧ xs.head? = some 48 then some 0
    else (minusZero xs).map Nat.succ

theorem located {xs n} (hit : minusZero xs = some n) :
    ∃ before after : Text, xs = before ++ [45,48] ++ after ∧ before.length = n := by
  induction xs generalizing n with
  | nil => cases hit
  | cons x xs ih =>
    rw [minusZero] at hit
    split at hit
    · rename_i ok
      obtain ⟨rfl,starts⟩ := ok
      cases xs with
      | nil => cases starts
      | cons y rest =>
        cases Option.some.inj starts
        cases hit
        exact ⟨[],rest,rfl,rfl⟩
    · cases f : minusZero xs with
      | none => rw [f] at hit; cases hit
      | some k =>
        rw [f] at hit
        cases hit
        obtain ⟨a,b,eq,len⟩ := ih f
        exact ⟨x::a,b,by rw [eq]; rfl,congrArg Nat.succ len⟩

def inspect (strict checkSign : Bool) : Action := fun s => do
  let t ← write strict "threw" (flag true) s
  let e ← fetch strict "err" t
  let ctor ← property t e "constructor"
  let want ← fetch strict "Test262Error" t
  guard (equal ctor want)
  if checkSign then
    let .primitive (.text message) ← property t e "message" | none
    let _ ← minusZero message
    normal t
  else normal t

def handler (strict checkSign : Bool) := TryCatch.catchAs "err" (inspect strict checkSign)

/-- Successful branches only. A non-throwing body cannot satisfy a
caught test. The handler writes through both lexical records to the
outer 'threw' binding, whose value is read again after scope exit. -/
def caught (strict checkSign : Bool) (c : Call) (s : World) : Option World := do
  guard (decide ((← fetch strict "threw" s) = flag false))
  let (.thrown e,t) ← c.run strict s | none
  let (.normal (some .undef),u) ← handler strict checkSign e t | none
  guard (decide ((← fetch strict "threw" u) = flag true))
  return u

def Caught (strict checkSign : Bool) (c : Call) (s u : World) :=
  fetch strict "threw" s = some (flag false) ∧
  (∃ e t, c.run strict s = some (.thrown e,t) ∧
    handler strict checkSign e t = some (.normal (some .undef),u)) ∧
  TryFlow.Execution .undef (c.run strict) (some (handler strict checkSign)) none s
    (.normal (some .undef),u) ∧
  fetch strict "threw" u = some (flag true)

theorem caught_sound {strict sign c s u} (ok : caught strict sign c s = some u) :
    Caught strict sign c s u := by
  unfold caught at ok
  obtain ⟨x,first,bound⟩ := unpack ok
  obtain ⟨a,test,rest⟩ := unpack bound
  have start := of_decide_eq_true (GeneratorMeta.guarded test)
  subst x
  obtain ⟨⟨r,t⟩,body,remainder⟩ := unpack rest
  cases r <;> try cases remainder
  rename_i e
  obtain ⟨⟨r,v⟩,handled,finishOk⟩ := unpack remainder
  cases r <;> try cases finishOk
  rename_i value
  cases value <;> try cases finishOk
  rename_i value
  cases value <;> try cases finishOk
  rename_i d
  cases d <;> try cases finishOk
  obtain ⟨y,last,checkOk⟩ := unpack finishOk
  obtain ⟨_,testEnd,eq⟩ := unpack checkOk
  have finish := of_decide_eq_true (GeneratorMeta.guarded testEnd)
  subst y
  cases eq
  refine ⟨first,⟨e,t,body,handled⟩,?_,last⟩
  exact TryFlow.caught body handled

end JsProof.Test262.HarnessSelf
