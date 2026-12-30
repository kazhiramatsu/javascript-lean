import Test262SmStrictWritesBase
import ObjectAssignmentProperty
import ObjectDeleteOperator
import Test262CompoundArithmetic

/-!
Reference operations use the ordinary assignment, update, and delete rules. The numeric key conversion for an update precedes Get and is reused for Put. Prefix and postfix can differ when Put failed without throwing. A separate Get after assignment executes only on the normal path.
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

open Objects.Compound (chain Flow chain_iff)
open JsProof.Test262.Compound.ArithmeticNumber (sum)

def conversion : Conversion.Operations Unit where
  get _ _ _ := none
  callable _ _ := false
  call _ _ _ _ := none

def arithmetic : Objects.Compound.Arithmetic Unit :=
  ⟨conversion,0,JsProof.Test262.Compound.numeric,JsProof.Test262.Compound.compute⟩

def deletion : Deletion.Hooks Unit Unit :=
  ⟨props,fun h => (.undef,h),fun _ _ _ => none⟩

def pureExpr (v : V) : Objects.Compound.Property.Expression Unit := fun h => some (.normal v,h)

def Query.operand (q : Query) : Deletion.Evaluation Unit Unit :=
  Deletion.computed (pureExpr q.base.value) (pureExpr q.access.raw)

def Query.assign (q : Query) (n : Nat) :=
  Assignment.Property.actions props q.strict (pureExpr q.base.value)
    (pureExpr q.access.raw) (pureExpr (num n))

def Query.updating (q : Query) :=
  Objects.Update.Property.actions arithmetic sum props q.strict
    (pureExpr q.base.value) (pureExpr q.access.raw)

def Query.read (q : Query) (h : Store) :=
  Objects.Compound.Property.read props h (q.base.value,q.access.raw)

def follow (q : Query) (readBack : Bool) (v : V) (h : Store) :=
  if readBack then (q.read h).map (Outcome.map Prod.snd) else some (.normal v,h)

def Follows (q : Query) (readBack : Bool) (v : V) (h : Store) (out : Outcome Unit V) :=
  if readBack then ∃ x, Objects.Compound.Property.Read props h (q.base.value,q.access.raw) x ∧
      Outcome.map Prod.snd x = out
  else (.normal v,h) = out

theorem follow_iff {q readBack v h out} :
    follow q readBack v h = some out ↔ Follows q readBack v h out := by
  unfold follow Follows
  cases readBack with
  | false => exact ⟨Option.some.inj,congrArg some⟩
  | true =>
    constructor
    · intro ok
      obtain ⟨x,hit,eq⟩ := Assign.map_some ok
      exact ⟨x,Objects.Compound.Property.read_iff.mp hit,eq⟩
    · rintro ⟨x,hit,rfl⟩
      have read : q.read h = some x := Objects.Compound.Property.read_iff.mpr hit
      rw [read];rfl

def run (q : Query) (h : Store) : Option (Outcome Unit V) :=
  match q.kind with
  | .delete => (Deletion.run deletion q.strict q.operand h).map (Outcome.map flag)
  | .assignment n again => chain (Assignment.run (q.assign n) h) (follow q again)
  | .update op => Objects.Update.run q.updating op h

def Executes (q : Query) (h : Store) (out : Outcome Unit V) :=
  match q.kind with
  | .delete => ∃ status, Deletion.Deletes deletion q.strict q.operand h status ∧
      Outcome.map flag status = out
  | .assignment n again => Flow (Assignment.run (q.assign n) h) (Follows q again) out
  | .update op => Objects.Update.Executes q.updating op h out

theorem run_iff {q h out} : run q h = some out ↔ Executes q h out := by
  unfold run Executes
  cases q.kind with
  | delete =>
    constructor
    · intro ok
      obtain ⟨raw,hit,eq⟩ := Assign.map_some ok
      exact ⟨raw,Deletion.run_iff.mp hit,eq⟩
    · rintro ⟨raw,hit,rfl⟩
      rw [Deletion.run_iff.mpr hit];rfl
  | assignment => exact chain_iff (fun _ _ _ => follow_iff)
  | update => exact Objects.Update.run_iff

theorem rejection {q : Query} {n again h u} (action : q.kind = .assignment n again)
    (denied : Assignment.Executes (q.assign n) h (.typeError,u)) :
    Executes q h (.typeError,u) := by
  unfold Executes
  rw [action]
  exact .failed (Assignment.run_iff.mpr denied)

theorem no_readback {q : Query} {n h v u} (action : q.kind = .assignment n false)
    (done : Executes q h (.normal v,u)) : v = num n := by
  unfold Executes at done
  rw [action] at done
  cases done with
  | normal hit next =>
    obtain ⟨_,_,_,_,rhs,_⟩ := Assignment.normal_iff.mp (Assignment.run_iff.mp hit)
    cases rhs
    change (Objects.Completion.normal _,_) = _ at next
    cases next
    rfl

theorem returned {q : Query} {h v t op} (action : q.kind = .update op)
    (done : Executes q h (.normal v,t)) :
    ∃ old new, Objects.Update.adjust sum op.dir old = some new ∧ op.returned old new = v := by
  unfold Executes at done
  rw [action] at done
  obtain ⟨_,_,_,_,_,old,_,new,_,_,_,adjust,_,result⟩ := Objects.Update.normal_iff.mp done
  exact ⟨old,new,adjust,result⟩

end JsProof.Test262.SmStrictWrites
