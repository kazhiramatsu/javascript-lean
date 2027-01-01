import FlowClassLiteralAdmission
import FlowClassLiteralBoundary

/-! The witness is separated at the source and trace levels. Its
    leading byte is 'v', so no nonempty prefix can be a comment
    header. The strict prologue cannot change the choice of body. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 11000
namespace JsProof.Test262.ObjectLiteral.LiteralFlow
open Values (Datum Text)
open Objects
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements isolate)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

open LiteralBoundary

theorem raw_injective {a b : String}
    (h : a.toByteArray.data.toList = b.toByteArray.data.toList) : a = b := by
  rcases a with ⟨⟨⟨xs⟩⟩,_⟩
  rcases b with ⟨⟨⟨ys⟩⟩,_⟩
  change xs = ys at h
  subst ys
  rfl

theorem script_injective {strict : Bool} {a b : String}
    (same : script strict a = script strict b) : a = b := by
  cases strict with
  | false => exact same
  | true =>
    have bytes := congrArg (fun s => s.toByteArray.data.toList) same
    change "\"use strict\";\n".toByteArray.data.toList ++ a.toByteArray.data.toList =
      "\"use strict\";\n".toByteArray.data.toList ++ b.toByteArray.data.toList at bytes
    exact raw_injective (List.append_cancel_left bytes)

theorem unique_body {header body : String} (eq : source = header ++ body)
    (comment : headerOK header = true) : body = source := by
  have bytes := congrArg (fun s => s.toByteArray.data.toList) eq
  rcases header with ⟨⟨⟨xs⟩⟩,valid⟩
  change source.toByteArray.data.toList = xs ++ body.toByteArray.data.toList at bytes
  cases xs with
  | nil => exact raw_injective bytes.symm
  | cons b bs =>
    have head : b = 118 :=
      congrArg (fun l => l.headD 0) bytes.symm
    subst b
    have no : headerOK ⟨⟨⟨118 :: bs⟩⟩,valid⟩ = false := rfl
    rw [no] at comment
    cases comment

theorem unique_program {strict ts p}
    (lex : LexedWith lexAll strict (script strict source) ts)
    (read : parse ts = some p) : p = program := by
  obtain ⟨header,body,eq,comment,seen⟩ := lex
  rw [unique_body (script_injective eq) comment,parsed.1] at seen
  cases seen
  rw [parsed.2] at read
  cases read
  rfl

theorem no_checked_pass (helper strict) :
    ¬ CheckedPass helper strict (script strict source) := by
  intro ok
  obtain ⟨ts,p,lex,read,accepted⟩ := checked_iff.mp ok
  rw [unique_program lex read,rejected] at accepted
  cases accepted

theorem creates_own (helper : Bool) : Traced false helper program ⟨final,[]⟩ := by
  apply statements_iff.mpr
  apply Flow.Batches.cons.mpr
  refine ⟨[],bound,[],relax_step (checked_step.mpr ⟨none,rfl,rfl⟩),?_,rfl⟩
  apply Flow.Batches.cons.mpr
  exact ⟨[],final,[],ordinary_write.mpr ⟨⟨4,rfl,Objects.set_iff.mpr rfl⟩,rfl⟩,.done,rfl⟩

theorem strict_boundary (helper strict) :
    ObjectLiteral.Pass helper strict (script strict source) ∧
    Traced false helper program ⟨final,[]⟩ ∧
    (¬ ∃ r, Traced true helper program r) ∧
    ¬ CheckedPass helper strict (script strict source) := by
  refine ⟨(separates helper strict).1,creates_own helper,?_,no_checked_pass helper strict⟩
  intro candidate
  have eq := check_iff.mp candidate
  rw [rejected] at eq
  cases eq

end JsProof.Test262.ObjectLiteral.LiteralFlow
