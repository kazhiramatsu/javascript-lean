import Test262SmTargetArgsCompare

/-!
A direct or spread constructor visit, including correspondence between the saved new.target and its post-write read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetArgs
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead current function step Active Rounds)
open Assign (indexKey lengthKey)
open Arguments (visible atIndex)

def Row.values (r : Row) := r.args.map num
def Row.expected (r : Row) := r.content.map num
def Row.supplied (r : Row) :=
  if r.spread then decide (SmTargetCall.vector r.values = some r.values) else true

theorem supplied_iff {r} :
    Row.supplied r = true ↔ (r.spread = true → SmTargetCall.Expanded r.values) := by
  unfold Row.supplied
  split
  · next yes =>
    rw [decide_eq_true_iff,SmTargetCall.vector_iff]
    exact ⟨fun ok _ => ok,fun ok => ok yes⟩
  · next no => exact ⟨fun _ eq => False.elim (no eq),fun _ => rfl⟩

def Row.accept (r : Row) :=
  (decide (0 < r.count) && decide (r.count ≤ 2^53)) &&
    (decide (r.values.length < Arrays.maxLength) &&
    (r.supplied && decide (r.expected = r.values)))

structure Visit (strict : Bool) (x : String) (v : V) (r : Row) (_i : Nat) (h t : Store) : Prop where
  vector : r.spread = true → SmTargetCall.Expanded r.values
  entry : SmTargetCall.Action strict (.direct []) true r.values h t
  checked : Compared r.expected (current strict true r.values h.nodes.length).args
  saved : Saved strict [x] (current strict true r.values h.nodes.length) v

theorem Visit.assertion {strict x v r i h t} (ran : Visit strict x v r i h t) :
    let f := current strict true r.values h.nodes.length
    ∀ outer, ∃ post, run ⟨f,before f.args⟩ v = some post ∧
      CallTarget.getNewTarget (some f::outer) = some (.object function) ∧
      CallTarget.getNewTarget (some post.frame::outer) = some (.object function) := by
  intro f outer
  have first := ran.entry.target outer
  exact ⟨_,ran.saved.execution,first,
    (ran.saved.holds _ _ ran.saved.execution).symm.trans first⟩

structure Trace (strict : Bool) (x : String) (v : V) (r : Row) (h t : Store) : Prop where
  positive : 0 < r.count
  upper : r.count ≤ 2^53
  short : r.values.length < Arrays.maxLength
  steps : Rounds r.count (Visit strict x v r) 0 r.count h t

theorem trace_iff {strict x v r h} (ok : Active h) :
    Row.accept r = true ↔ ∃ t, Trace strict x v r h t ∧ Active t := by
  rw [Row.accept,Bool.and_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff,
    Bool.and_eq_true_iff,decide_eq_true_iff,Bool.and_eq_true_iff,supplied_iff,decide_eq_true_iff]
  constructor
  · rintro ⟨⟨positive,limit⟩,short,supply,values⟩
    have move : ∀ i s, i < r.count → Active s → ∃ t, Visit strict x v r i s t ∧ Active t := by
      intro i s _ ready
      have entered := SmTargetCall.action strict (.direct []) true r.values ready
      exact ⟨_,⟨supply,entered,(compare_iff short).mp values,
        save strict [x] (current strict true r.values s.nodes.length) short v⟩,entered.preserves.1⟩
    obtain ⟨u,steps,ready⟩ := SmTargetCall.execute limit move r.count (Nat.zero_add _) ok
    exact ⟨u,⟨positive,limit,short,steps⟩,ready⟩
  · rintro ⟨t,trace,_⟩
    obtain ⟨_,_,_,last⟩ := trace.steps.last trace.positive
    exact ⟨⟨trace.positive,trace.upper⟩,trace.short,last.vector,last.checked.inputs⟩

theorem Trace.count {strict x v r h t} (ok : Trace strict x v r h t) :
    t.nodes.length = h.nodes.length + r.count := by
  have cnt := ok.steps.linear (fun s => s.nodes.length) 1
    (fun _ _ _ hit => hit.entry.preserves.2.2)
  rw [Nat.mul_one] at cnt
  exact cnt

end JsProof.Test262.SmTargetArgs
