import Test262SmStrictArrayWrites

/-!
Each complete invocation uses the library's execution judgment with its own work metric. The caller's strictness does not affect these throwing operations. A rejected schedule does not count as an observed TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictArray
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

inductive Route where
  | sort | reverse | update (m : ArrayUpdate.Method)

def route : Method → Route
  | .sort => .sort
  | .reverse => .reverse
  | .splice => .update (.cut .splice)
  | .shift => .update (.ends .shift)
  | .pop => .update (.ends .pop)
  | .unshift => .update (.ends .unshift)

def budget := 32

def perform (arr : Bool) (h : Memory) (args : List Nat) :
    Route → Option (Outcome MaybeError V)
  | .sort => ArraySort.invoke (sorting arr) h ⟨.sort,.object source,.undef⟩ budget
  | .reverse => ArrayRange.invoke (range arr) h ⟨.reverse,.object source,[]⟩ budget
  | .update m => ArrayUpdate.invoke (edit arr) h ⟨m,.object source,args.map num⟩ budget

def Executes (arr : Bool) (h : Memory) (args : List Nat)
    (out : Outcome MaybeError V) (n : Nat) : Route → Prop
  | .sort => ArraySort.Executes (sorting arr) h ⟨.sort,.object source,.undef⟩ out n
  | .reverse => ArrayRange.Executes (range arr) h ⟨.reverse,.object source,[]⟩ out n
  | .update m => ArrayUpdate.Executes (edit arr) h ⟨m,.object source,args.map num⟩ out n

theorem perform_iff {arr h args r out} :
    perform arr h args r = some out ↔ ∃ n, Executes arr h args out n r ∧ n ≤ budget := by
  cases r with
  | sort => exact ArraySort.invoke_iff
  | reverse => exact ArrayRange.invoke_iff
  | update => exact ArrayUpdate.invoke_iff

theorem deterministic {arr h args x y i j r}
    (a : Executes arr h args x i r) (b : Executes arr h args y j r) : x = y := by
  cases r with
  | sort => exact ArraySort.Executes.deterministic a b
  | reverse => exact ArrayRange.Executes.deterministic a b
  | update => exact ArrayUpdate.Executes.deterministic a b

def run (q : Invocation) : Option (Outcome MaybeError V) := do
  let o ← q.seed.prepare
  let t ← reference q.seed.array q.method (initial q.method o)
  perform q.seed.array t q.args (route q.method)

def Invoked (q : Invocation) (out : Outcome MaybeError V) :=
  ∃ o t n, q.seed.Prepared o ∧ Resolved q.seed.array q.method (initial q.method o) t ∧
    Executes q.seed.array t q.args out n (route q.method) ∧ n ≤ budget

theorem invoke_iff {q out} : run q = some out ↔ Invoked q out := by
  constructor
  · intro ok
    obtain ⟨o,a,ok⟩ := unpack ok
    obtain ⟨t,b,done⟩ := unpack ok
    obtain ⟨n,c,d⟩ := perform_iff.mp done
    exact ⟨o,t,n,prepared_iff.mp a,reference_iff.mp b,c,d⟩
  · rintro ⟨o,t,n,a,b,c,d⟩
    exact repack (prepared_iff.mpr a) (repack (reference_iff.mpr b) (perform_iff.mpr ⟨n,c,d⟩))

theorem Invoked.unique {q x y} (a : Invoked q x) (b : Invoked q y) : x = y :=
  Option.some.inj ((invoke_iff.mpr a).symm.trans (invoke_iff.mpr b))

theorem independent (q : Invocation) (str packet : Bool) :
    run {q with strict := str, packet := packet} = run q := rfl

-- On an abrupt edit the trace ends immediately after the failed
-- operation. The previously successful operations retain all effects.
theorem edit_prefix {arr h jobs tr} (done : ArrayEdit.Steps (edit arr) h jobs tr)
    (failed : tr.result = .typeError) :
    ∃ before a after prior, jobs = before ++ a :: after ∧ tr.actions = before ++ [a] ∧
      ArrayEdit.Steps (edit arr) h before ⟨.normal (),prior,before⟩ ∧
      ArrayEdit.Action.perform (edit arr) prior a = some (.typeError,tr.heap) := by
  have hits := done.committed (fun normal => by rw [failed] at normal;cases normal)
  rw [failed] at hits
  exact hits

theorem range_prefix {arr h jobs t} (done : ArrayRange.Steps (range arr) h jobs (.typeError,t)) :
    ∃ before a after prior, jobs = before ++ a :: after ∧
      ArrayRange.Steps (range arr) h before (.normal (),prior) ∧
      ArrayRange.Action.perform (range arr) prior a = some (.typeError,t) :=
  done.committed (by intro h;cases h)

end JsProof.Test262.SmStrictArray
