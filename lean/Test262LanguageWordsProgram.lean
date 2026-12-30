import Test262LanguageWordsCells

/-!
A spelling that binds a name may also reference it. These tests use
fresh global names and temporaries in independent lexical environments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LanguageWords
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Input Lexeme)
open Negative.Names (Permitted violation)
open Directive (key number)

/-- Only fresh ordinary global properties are projected. The two uppercase
controls and await are admitted explicitly. LexicalDeclaration forbids
the bound name let even in a non-strict block. -/
def scope (x : String) :=
  Realm.available x || x == "Implements" || x == "IMPLEMENTS" || x == "await" ||
    (Negative.Names.strictWord x && x != "let" && x != "yield")

inductive Program where
  | single (w : Spelling) (n claim : Option Nat)
  | shadow (x : String) (a b c d e f : Nat)
  deriving Repr, Lean.ToExpr

def validClaim (n : Option Nat) : Option Nat → Bool
  | none => true
  | some expected => decide (n = some expected)

def approved (sloppy : Bool) : Program → Bool
  | .single w n want =>
    !sloppy && scope w.text && !w.escaped && allowed true w && validClaim n want
  | .shadow x .. =>
    sloppy && scope x && Negative.Names.strictWord x && allowed false ⟨x,false⟩

def Shadowed (x : String) (a b c d e f : Nat) :=
  let k := key x
  let s := installed k (number b)
  (∀ esc, Permitted false (Spelling.asRole ⟨x,esc⟩ .binding) ∧
     ¬ Permitted true (Spelling.asRole ⟨x,esc⟩ .binding)) ∧
  create false k none = some (installed k .undef) ∧
  LexicalDynamic.declare (installed k .undef).target k false =
    some (installed k .undef).target ∧
  (installed k .undef).assign (.script false) k (number a) = some (installed k (number a)) ∧
  (installed k (number a)).assign (.script false) k (number b) = some s ∧
  s.read (.script false) k = some (number b) ∧
  Block s false k true (number c) ∧ Block s false k true (number d) ∧
  Block s false k false (number e) ∧ Block s false k false (number f) ∧
  s.target.own k = some (TopLevel.varProperty (number b))

theorem shadows (strictOnly : Negative.Names.strictWord x = true)
    (permitted : allowed false ⟨x,false⟩ = true) (a b c d e f : Nat) :
    Shadowed x a b c d e f := by
  obtain ⟨varDecl,again,first,second,result⟩ := redeclared (key x) a b
  refine ⟨?_,varDecl,again,first,second,result,block ..,block ..,block ..,block ..,own ..⟩
  intro esc
  refine ⟨accepted_iff.mp permitted,?_⟩
  intro impossible
  have wrong : Negative.Names.strictWord x = false := impossible.contextual rfl
  rw [strictOnly] at wrong
  cases wrong

def Single (w : Spelling) (n claim : Option Nat) :=
  ∀ mode : Bool,
    Permitted mode (w.asRole .binding) ∧ Permitted mode (w.asRole .reference) ∧
    create mode (key w.text) n = some (installed (key w.text) (value n)) ∧
    (installed (key w.text) (value n)).target.own (key w.text) =
      some (TopLevel.varProperty (value n)) ∧
    ∀ v, claim = some v →
      (installed (key w.text) (value n)).read (.script mode) (key w.text) = some (number v)

theorem single (ok : allowed true w = true) (hit : validClaim n claim = true) :
    Single w n claim := by
  intro mode
  have bound : Permitted mode (w.asRole .binding) := by
    cases mode with
    | false => exact (accepted_iff.mp ok).sloppy
    | true => exact accepted_iff.mp ok
  refine ⟨bound,reference bound,created ..,own ..,?_⟩
  rintro m rfl
  have eq : n = some m := of_decide_eq_true hit
  rw [eq];exact read ..

def Observed (sloppy : Bool) (p : Program) :=
  approved sloppy p = true ∧
  match p with
  | .single w n want => Single w n want
  | .shadow x a b c d e f => Shadowed x a b c d e f

theorem approved_iff {p : Program} : approved sloppy p = true ↔ Observed sloppy p := by
  refine ⟨fun ok => ⟨ok,?_⟩,fun e => e.1⟩
  cases p with
  | single w n want =>
    simp only [approved,Bool.and_eq_true] at ok
    exact single ok.1.2 ok.2
  | shadow x a b c d e f =>
    simp only [approved,Bool.and_eq_true] at ok
    exact shadows ok.1.2 ok.2 a b c d e f

end JsProof.Test262.LanguageWords
