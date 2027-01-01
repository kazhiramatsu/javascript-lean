import JSourceNamedTrace

/-! Retain the three uses of the identifier and both property
    spellings from the lexer. The message is inert and may vary.
    The parser and the proof of the expected assertion are required
    independently of this spelling check. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open JsProof.Test262

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Control Script
variable {cfg : Input} {st post : E .t_state} {mode w e c : Bool}
  {name word : Text} {v : Objects.Value} {i : Nat}

variable {p : StringAccess} {o : Objects.Object} {out : E .t_out}
  {cx : E .t_execution_ctx}
open Typed.Invariant.Script.Global hiding Key

variable {tokens : Lex.Tokens} {program : StringExotic.Program} {helpers : Bool}
  {localName field : String} {n : Nat}

def Named.pattern (localName field : String) (text : Text) (n : Nat) (message : Text) :
    List Lex.Kind :=
  [.word "var",.word localName,.gt,.word "new",.word "String",.lp,.text text,.rp,.semi,
   .word localName,.dot,.word field,.gt,.decimal n,.semi,
   .word "assert",.dot,.word "sameValue",.lp,.word localName,.lb,
   .text (Assignments.ascii field),.rb,.comma,.decimal n,.comma,.text message,.rp,.semi]

def Named.message (tokens : Lex.Tokens) : Text :=
  match (tokens.map Lex.Token.kind).reverse with
  | .semi :: .rp :: .text msg :: .comma :: _ => msg
  | _ => []

def Named.Same (program : StringExotic.Program) (k : Text) (x : Datum) :=
  program.setup.write = some (k,x) ∧ program.tests = [.same (.literal (.text k)) x]

def Named.Linked (cfg : Input) (mode : Bool) (tokens : Lex.Tokens)
    (program : StringExotic.Program) (localName field : String) (n : Nat) :=
  StringExotic.parse tokens = some program ∧
  (∃ msg, tokens.map Lex.Token.kind = Named.pattern localName field program.setup.text n msg) ∧
  program.setup.construct = true ∧
  ∃ p : StringAccess, p.job.text = program.setup.text ∧
    p.job.word = Assignments.ascii field ∧ p.job.value = .number (Number.ofNat n) ∧
    Named.Same program p.job.word p.job.value ∧ p.job.world true = program.setup.after ∧
    ∃ valid : Text.Representable (Assignments.ascii localName),
      Named.Trace p valid cfg mode false

theorem Named.link (project : Projects (Execution.Derives cfg))
    (prior : StringAccess.Compared cfg cx mode helpers program)
    (parse : StringExotic.parse tokens = some program)
    (shape : tokens.map Lex.Token.kind =
      Named.pattern localName field program.setup.text n (Named.message tokens))
    (construct : program.setup.construct = true)
    (same : Named.Same program (Assignments.ascii field) (.number (Number.ofNat n)))
    (valid : Text.Representable (Assignments.ascii localName))
    (allowed : Property.admits (Assignments.ascii localName) = true)
    (other : Assignments.ascii field ≠ Restore.decimalUnits) :
    Named.Linked cfg mode tokens program localName field n := by
  obtain ⟨_,_,_,f,perWrite,_⟩ := prior
  obtain ⟨base,p,job,installed⟩ := perWrite _ _ same.1
  have saved := installed.2.2.2.2.1
  have missing : p.job.current = none :=
    Option.isNone_iff_eq_none.mp ((p.run_iff project).mp saved).1.symm
  refine ⟨parse,⟨_,shape⟩,construct,p,?_,?_,?_,?_,?_,valid,
    (Named.trace_iff project valid allowed missing).mpr ?_⟩
  · rw [job]
    rfl
  · rw [job]
    rfl
  · rw [job]
    rfl
  · rw [job]
    exact same
  · rw [job]
    exact base.2.1
  · rw [job]
    exact other
end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Named.link
