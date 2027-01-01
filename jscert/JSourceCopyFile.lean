import JSourceCopyLog

/-! The pinned Pass is preserved. Additional evidence binds the rows
    to its token stream, program and all promised destinations.
    The iff is conditional only on that parser and original Passed. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Objects Values
open JsProof.Test262
open Objects.TypedArrays.Transfer
open TypedSetPrimitive (Task Memory)
open TypedArrayFamily (Family)
open TypedArrayStates (targetId)
open ArraySearch (truncate toLength)
open Assign (lengthKey indexKey)

open TypedSetPrimitive (ops)
variable {k : Family} {a : Task} {str : Text} {d : StringCopy.Plan}
  {z h t : Memory} {o : Object} {i index len : Nat}

open TypedSetPrimitive (OutcomeOf Executes)
variable {cfg : Concrete.Input} {cx : Typed.E .t_execution_ctx}
  {start : Nat} {seen : Text} {xs : ByteConversions.Column}

variable {ts : TypedSetPrimitive.Tokens} {p : TypedSetPrimitive.Program}
  {lines : List Text} {strict : Bool} {effective src header body : String}

theorem StringCopy.rows_iff (cfg : Concrete.Input) (cx : Typed.E .t_execution_ctx)
    (parsed : TypedSetPrimitive.parse ts = some p) (passed : TypedSetPrimitive.Passed p) :
    StringCopy.Rows cfg cx p.k p.tasks lines ↔ lines = StringCopy.strings p.tasks := by
  refine ⟨StringCopy.Rows.identify,?_⟩
  rintro rfl
  exact StringCopy.rows cfg cx fun a hit => ⟨StringCopy.bound parsed hit,passed.2.2 a hit⟩

structure StringCopy.File (cfg : Concrete.Input) (cx : Typed.E .t_execution_ctx)
    (strict : Bool) (effective : String) (ts : TypedSetPrimitive.Tokens)
    (p : TypedSetPrimitive.Program) (lines : List Text) : Prop where
  lex : LexedWith TypedSetPrimitive.lexAll strict effective ts
  parsed : TypedSetPrimitive.parse ts = some p
  passed : TypedSetPrimitive.Passed p
  rows : StringCopy.Rows cfg cx p.k p.tasks lines

theorem StringCopy.File.original (file : StringCopy.File cfg cx strict effective ts p lines) :
    TypedSetPrimitive.Pass strict effective :=
  ⟨ts,p,file.lex,file.parsed,file.passed⟩

theorem StringCopy.pass_iff (cfg : Concrete.Input) (cx : Typed.E .t_execution_ctx) :
    TypedSetPrimitive.Pass strict effective ↔
    ∃ ts p lines, StringCopy.File cfg cx strict effective ts p lines := by
  constructor
  · rintro ⟨ts,p,lex,parsed,passed⟩
    exact ⟨ts,p,_,lex,parsed,passed,(StringCopy.rows_iff cfg cx parsed passed).mpr rfl⟩
  rintro ⟨_,_,_,file⟩
  exact file.original

theorem StringCopy.File.exact (file : StringCopy.File cfg cx strict effective ts p lines)
    (other : List Text) :
    StringCopy.File cfg cx strict effective ts p other ↔ other = lines := by
  constructor
  · intro more
    exact more.rows.identify.trans file.rows.identify.symm
  rintro rfl
  exact file

theorem StringCopy.File.log (file : StringCopy.File cfg cx strict effective ts p lines)
    (ok : TypedSetPrimitive.verify p = true) :
    StringCopy.logs p = lines :=
  (StringCopy.recorded ok).trans file.rows.identify.symm

theorem StringCopy.replay (cfg : Concrete.Input) (cx : Typed.E .t_execution_ctx)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : TypedSetPrimitive.lexAll body = .ok ts)
    (parsed : TypedSetPrimitive.parse ts = some p) (ok : TypedSetPrimitive.verify p = true)
    (observed : StringCopy.strings p.tasks = lines) (strict : Bool) :
    StringCopy.File cfg cx strict (script strict src) ts p lines :=
  ⟨lexedWith TypedSetPrimitive.lexAll bind comment lex strict,parsed,
    TypedSetPrimitive.verified ok,
    (StringCopy.rows_iff cfg cx parsed (TypedSetPrimitive.verified ok)).mpr observed.symm⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringCopy.rows_iff
#print axioms JsProof.JSCert.Source.StringCopy.File.original
#print axioms JsProof.JSCert.Source.StringCopy.pass_iff
#print axioms JsProof.JSCert.Source.StringCopy.File.exact
#print axioms JsProof.JSCert.Source.StringCopy.File.log
#print axioms JsProof.JSCert.Source.StringCopy.replay
