import Test262SmStrictSyntaxCompile
import TestNegativeParameters

/-!
Parameter arity, uniqueness and simple-list conditions for ordinary functions and setters. All names admitted by the reader are ordinary identifiers or the two restricted bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictFormals
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)
open SmStrictSyntax (Shape Request Probe Decoded analyze mode prologue)
open Negative.Bindings (Parameter Definition boundNames arity CorrectArity simple simple_iff Simple distinct_iff signatureOk Signature)

theorem arity_iff {kind ps} : arity kind ps = true ↔ CorrectArity kind ps := by
  refine ⟨?_,fun h => h.checked⟩
  intro ok
  cases kind with
  | function => exact .fn
  | arrow => exact .arrow
  | method => exact .method
  | getter => cases ps with
    | nil => exact .get
    | cons => cases ok
  | setter =>
    cases ps with
    | nil => cases ok
    | cons p rest =>
      cases p <;> cases rest <;> first | constructor | cases ok

-- The negative checker provides the necessary conditions. Within the
-- parser's closed heads we also prove their sufficiency.
theorem signature_iff {strict kind own ps} :
    signatureOk strict kind own ps = true ↔ Signature strict kind own ps := by
  refine ⟨?_,fun h => h.checked⟩
  intro ok
  obtain ⟨left,duplicates⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨arity,directive⟩ := Bool.and_eq_true_iff.mp left
  refine ⟨arity_iff.mp arity,?_,?_⟩
  · intro yes
    rw [yes] at directive
    exact simple_iff.mp directive
  · intro need
    have all : (strict || own || kind.unique || !simple ps) = true := by
      rcases need with yes|yes|yes|complex
      · rw [yes]; rfl
      · rw [yes,Bool.or_true];rfl
      · rw [yes,Bool.or_true];rfl
      · cases h : simple ps
        · exact Bool.or_true _
        · exact (complex (simple_iff.mp h)).elim
    rw [all] at duplicates
    exact distinct_iff.mp duplicates

structure Form where
  inherited : Bool
  own : Bool
  kind : Definition
  name : Option String
  parameters : List Parameter
  deriving Repr

def Form.names (f : Form) := f.name.toList ++ boundNames f.parameters

def clear : List String → Bool
  | [] => true
  | x::rest => !Negative.Names.restricted x && clear rest

theorem clear_iff {xs} :
    clear xs = true ↔ ∀ x ∈ xs, Negative.Names.restricted x = false := by
  induction xs with
  | nil => exact ⟨(fun _ _ mem => nomatch mem),fun _ => rfl⟩
  | cons x xs ih =>
    rw [clear,Bool.and_eq_true,Bool.not_eq_true',ih]
    constructor
    · rintro ⟨first,rest⟩ y mem
      cases mem with
      | head => exact first
      | tail _ restMem => exact rest y restMem
    · intro all
      exact ⟨all x (.head _),fun y mem => all y (.tail _ mem)⟩

def Form.valid (f : Form) :=
  signatureOk f.inherited f.kind f.own f.parameters &&
    (!(mode f.inherited f.own) || clear f.names)

def Form.invalid (f : Form) := !f.valid

structure Form.Legal (f : Form) : Prop where
  signature : Signature f.inherited f.kind f.own f.parameters
  bindings : mode f.inherited f.own = true →
    ∀ x ∈ f.names, Negative.Names.restricted x = false

theorem legal_iff (f : Form) : f.invalid = false ↔ f.Legal := by
  unfold Form.invalid Form.valid
  rw [Bool.not_eq_false',Bool.and_eq_true,signature_iff]
  constructor
  · rintro ⟨head,names⟩
    refine ⟨head,fun strict => ?_⟩
    rw [strict] at names
    exact clear_iff.mp names
  · intro ok
    refine ⟨ok.signature,?_⟩
    cases h : mode f.inherited f.own with
    | false => rfl
    | true => exact clear_iff.mpr (ok.bindings h)

theorem duplicates {f : Form} (legal : f.Legal) (repeated : ¬(boundNames f.parameters).Nodup) :
    f.inherited = false ∧ f.own = false ∧ f.kind.unique = false ∧ Simple f.parameters := by
  have necessary := legal.signature.alwaysUnique
  cases h : f.inherited
  · cases k : f.own
    · cases u : f.kind.unique
      · cases e : simple f.parameters with
        | true => exact ⟨rfl,rfl,rfl,simple_iff.mp e⟩
        | false =>
          exact (repeated (necessary (.inr (.inr (.inr (fun yes =>
            Bool.noConfusion (e.symm.trans (simple_iff.mpr yes)))))))).elim
      · exact (repeated (necessary (.inr (.inr (.inl u))))).elim
    · exact (repeated (necessary (.inr (.inl k)))).elim
  · exact (repeated (necessary (.inl h))).elim

end JsProof.Test262.SmStrictFormals
