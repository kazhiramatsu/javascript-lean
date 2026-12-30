import Test262SmStrictSyntaxCompile

/-!
FunctionDeclaration may occupy a statement-list slot. Annex B.3.1 and B.3.3 admit two additional slots in non-strict code. A parenthesized function expression can occur in a Statement position. A strict with statement remains forbidden.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictStatement
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open SmStrictSyntax (Shape Request Probe Decoded analyze mode prologue)

abbrev lex := SmGeneratorSyntax.lex
abbrev scheme := SmGeneratorSyntax.scheme
abbrev piece := SmGeneratorSyntax.piece
abbrev Program := SmStrictSyntax.Program
abbrev parse := SmStrictSyntax.parse

inductive Place where
  | body | block | switchCase | tryBlock
  | branch | label
  | whileLoop | doLoop | forLoop | forIn | withScope
  deriving Repr,DecidableEq

inductive Kind where
  | declaration | expression
  deriving Repr,DecidableEq

structure Form where
  outer : Bool
  inner : Option Bool
  place : Place
  kind : Kind
  deriving Repr

def Form.strict (f : Form) :=
  match f.inner with
  | none => f.outer
  | some own => mode f.outer own

def Place.list : Place → Bool
  | .body | .block | .switchCase | .tryBlock => true
  | _ => false

def Place.annex : Place → Bool
  | .branch | .label => true
  | _ => false

inductive Permitted : Bool → Place → Kind → Prop where
  | statementList : p.list = true → Permitted strict p .declaration
  | labelled : Permitted false .label .declaration
  | unbraced : Permitted false .branch .declaration
  | expression : (p = Place.withScope → strict = false) → Permitted strict p .expression

def reject (strict : Bool) (p : Place) : Kind → Bool
  | .declaration => !(p.list || (!strict && p.annex))
  | .expression => match p with | .withScope => strict | _ => false

theorem permitted_iff {s p k} : reject s p k = false ↔ Permitted s p k := by
  constructor
  · intro h
    cases k with
    | declaration =>
      rw [reject,Bool.not_eq_false',Bool.or_eq_true] at h
      rcases h with a|b
      · exact .statementList a
      · obtain ⟨e,b⟩ := Bool.and_eq_true_iff.mp b
        have eq := (Bool.not_eq_true' _).mp e
        subst s
        cases p <;> first | exact .labelled | exact .unbraced | cases b
    | expression =>
      exact .expression (fun e => by cases e;exact h)
  · intro h
    cases h with
    | statementList ok => rw [reject,ok];rfl
    | labelled | unbraced => rfl
    | expression ok =>
      cases p <;> first | rfl | exact ok rfl

def Form.Legal (f : Form) := Permitted f.strict f.place f.kind
def Form.invalid (f : Form) := reject f.strict f.place f.kind

theorem legal_iff (f : Form) : f.invalid = false ↔ f.Legal := permitted_iff

theorem inherited (inner : Bool) (p : Place) (k : Kind) :
    (Form.mk true (some inner) p k).strict = true := rfl

theorem noAnnexLoop {p : Place} (list : p.list = false) (legacy : p.annex = false)
    (s : Bool) : ¬ Permitted s p .declaration := by
  rw [← permitted_iff,reject,list,legacy,Bool.and_false,Bool.or_false];decide

theorem strictAnnex {p : Place} (legacy : p.annex = true) :
    Permitted false p .declaration ∧ ¬ Permitted true p .declaration ∧
    Permitted true p .expression := by
  cases p <;> cases legacy <;> exact ⟨permitted_iff.mp rfl,fun h => Bool.noConfusion (permitted_iff.mpr h),
      permitted_iff.mp rfl⟩

end JsProof.Test262.SmStrictStatement
