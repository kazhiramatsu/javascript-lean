import Test262SmTargetCallActivation

/-!
An inductive proof reuses the argument acquisition and the NewTarget comparison at each fresh frame. Each accepted row executes exactly its positive bound. The final constructor result is a new receiver with the actual target's prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetCall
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

def Row.accept (r : Row) :=
  (decide (0 < r.iterations) && decide (r.iterations ≤ 2^53)) && (supplied r && checks r)

structure Visit (strict : Bool) (m : Mode) (r : Row) (_i : Nat) (h t : Store) : Prop where
  vector : r.expanded = true → Expanded r.args
  entry : Action strict m r.construct r.args h t
  assertion : Compares (current strict r.construct r.args h.nodes.length)

def Trace (strict : Bool) (m : Mode) (r : Row) (h t : Store) :=
  0 < r.iterations ∧ r.iterations ≤ 2^53 ∧
    Rounds r.iterations (Visit strict m r) 0 r.iterations h t

theorem row_iff {strict m r h} (ok : Active h) :
    Row.accept r = true ↔ ∃ t, Trace strict m r h t ∧ Active t := by
  rw [Row.accept,Bool.and_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff,
    Bool.and_eq_true_iff,supplied_iff]
  constructor
  · rintro ⟨⟨positive,limit⟩,vectors,compare⟩
    have move : ∀ i s, i < r.iterations → Active s → ∃ t, Visit strict m r i s t ∧ Active t := by
      intro i s _ good
      have call := action strict m r.construct r.args good
      obtain ⟨_,args,value,_⟩ := exact_target strict r.construct r.args s.nodes.length
      exact ⟨_,⟨vectors,call,(compares args value).mp compare⟩,call.preserves.1⟩
    obtain ⟨u,ran,final⟩ := execute limit move r.iterations (Nat.zero_add _) ok
    exact ⟨u,⟨positive,limit,ran⟩,final⟩
  · rintro ⟨t,⟨positive,limit,ran⟩,_⟩
    obtain ⟨i,u,_,last⟩ := ran.last positive
    obtain ⟨_,args,value,_⟩ := exact_target strict r.construct r.args u.nodes.length
    exact ⟨⟨positive,limit⟩,last.vector,(compares args value).mpr last.assertion⟩

theorem Trace.count {strict m r h t} (ok : Trace strict m r h t) :
    t.nodes.length = h.nodes.length + r.iterations * (if r.construct then 1 else 0) :=
  ok.2.2.linear (fun s => s.nodes.length) _ (fun _ _ _ hit => hit.entry.preserves.2.2)

theorem Trace.finalObject {strict m r h t} (ok : Trace strict m r h t) (constructs : r.construct = true) :
    ∃ old : Store, old.node old.nodes.length = none ∧ t.node old.nodes.length = some cell ∧
      result r.construct old = .object old.nodes.length ∧ old.nodes.length + 1 = t.nodes.length := by
  obtain ⟨_,u,_,last⟩ := ok.2.2.last ok.1
  have entry := last.entry
  rw [constructs] at entry
  obtain ⟨old,fresh,done⟩ := entry.allocated
  rw [constructs]
  exact ⟨u,old,fresh,done,entry.preserves.2.2.symm⟩

def batch : List Row → Bool
  | [] => true
  | r::rs => r.accept && batch rs

inductive Batch (strict : Bool) (m : Mode) : List Row → Store → Store → Prop
  | empty : Batch strict m [] h h
  | more : Trace strict m r h t → Active t → Batch strict m rs t u → Batch strict m (r::rs) h u

theorem batch_iff {strict m rs h} (ready : Active h) :
    batch rs = true ↔ ∃ t, Batch strict m rs h t := by
  induction rs generalizing h with
  | nil =>
    exact ⟨fun _ => ⟨_,.empty⟩,fun _ => rfl⟩
  | cons r rs ih =>
    rw [batch,Bool.and_eq_true_iff,row_iff (strict:=strict) (m:=m) ready]
    constructor
    · rintro ⟨⟨t,trace,active⟩,tail⟩
      obtain ⟨u,rest⟩ := (ih active).mp tail
      exact ⟨u,.more trace active rest⟩
    · rintro ⟨_,ran⟩
      cases ran with
      | more trace active rest => exact ⟨⟨_,trace,active⟩,(ih active).mpr ⟨_,rest⟩⟩

end JsProof.Test262.SmTargetCall
