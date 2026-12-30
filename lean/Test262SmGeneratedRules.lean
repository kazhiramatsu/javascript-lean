import Test262SmCompileOrder
import Test262SmEvalSyntaxCaught

/-!
Closed bad-token productions for the dynamic constructor and the inner Script. Every loop head is considered for both forbidden endings. A valid async function declaration is the negative control.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGenerated
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

inductive Profile where
  | ordinary | generator
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Decl where
  | mutable | lexical | fixed
  deriving DecidableEq, Repr, Lean.ToExpr

def Decl.unit : Decl → Text
  | .mutable => ascii "var"
  | .lexical => ascii "let"
  | .fixed => ascii "const"

inductive Head where
  | binding | initialized | pair | array | arrayInit | object | objectInit
  deriving DecidableEq, Repr, Lean.ToExpr

def Head.unit : Head → Text
  | .binding => ascii "a"
  | .initialized => ascii "a = 0"
  | .pair => ascii "a, b"
  | .array => ascii "[a]"
  | .arrayInit => ascii "[a] = 0"
  | .object => ascii "{a}"
  | .objectInit => ascii "{a} = 0"

inductive Edge where
  | colon | bare | comma | init
  deriving DecidableEq, Repr, Lean.ToExpr

def Edge.part : Edge → Text
  | .colon => ascii ": a"
  | .bare => []
  | .comma => ascii ", "
  | .init => ascii " = 0"

def Edge.literal : Edge → Text
  | .colon => ascii "({async async: 0})"
  | .bare => ascii "({async async})"
  | .comma => ascii "({async async, })"
  | .init => ascii "({async async = 0} = {})"

inductive Form where
  | statement | nameless | named
  deriving DecidableEq, Repr, Lean.ToExpr

def Form.head : Form → Text
  | .statement => ascii "async function f()"
  | .nameless => ascii "void async function()"
  | .named => ascii "void async function f()"

inductive Clause where
  | classic | forIn
  deriving DecidableEq, Repr, Lean.ToExpr

def Clause.suffix : Clause → Text
  | .classic => ascii " ;;) ;"
  | .forIn => ascii " in null) ;"

inductive Fragment where
  | object (endToken : Edge)
  | binding (keyword : Decl) (endToken : Edge)
  | expressionBody (form : Form)
  | noHead
  | loop (keyword : Option Decl) (head : Head) (endToken : Clause)
  | valid
  deriving DecidableEq, Repr, Lean.ToExpr

def loopKey (d : Option Decl) := (d.map Decl.unit).getD []

def bindingTail (e : Edge) :=
  ascii " {async async" ++ e.part ++ ascii "} = {}"

def Fragment.source : Fragment → Text
  | .object e => e.literal
  | .binding d e => d.unit ++ bindingTail e
  | .expressionBody form => form.head ++ ascii " 0"
  | .noHead => ascii "for await (;;) ;"
  | .loop d h e => ascii "for await (" ++ loopKey d ++ [32] ++ h.unit ++ e.suffix
  | .valid => ascii "async function f() {}"

def Fragment.kind : Fragment → Profile
  | .noHead | .loop .. => .generator
  | _ => .ordinary

def Fragment.script (f : Fragment) : Text :=
  match f.kind with
  | .ordinary => f.source
  | .generator => ascii "async function* f() { " ++ f.source ++ ascii " }"

inductive Mode where
  | functionBody | generatorBody | script
  deriving DecidableEq, Repr

def Fragment.grammar (f : Fragment) : Mode :=
  if f.kind = .ordinary then .functionBody else .generatorBody

def envelope : Mode → Text → Text
  | .script,s => ascii "async function* f() { " ++ s ++ ascii " }"
  | _,s => s

inductive Invalid : Mode → Text → Prop where
  | property (allowed : m ≠ .generatorBody) (e : Edge) : Invalid m e.literal
  | binding (allowed : m ≠ .generatorBody) (d : Decl) (e : Edge) :
      Invalid m (d.unit ++ bindingTail e)
  | braces (allowed : m ≠ .generatorBody) (f : Form) :
      Invalid m (f.head ++ ascii " 0")
  | empty (allowed : m ≠ .functionBody) :
      Invalid m (envelope m (ascii "for await (;;) ;"))
  | noOf (allowed : m ≠ .functionBody) (d : Option Decl) (h : Head) (e : Clause) :
      Invalid m (envelope m (ascii "for await (" ++ loopKey d ++ [32] ++ h.unit ++ e.suffix))

def Fragment.bad : Fragment → Bool
  | .valid => false
  | _ => true

theorem syntax_failure {f : Fragment} (hit : f.bad = true) : Invalid f.grammar f.source ∧ Invalid .script f.script := by
  cases f with
  | valid => cases hit
  | object e => exact ⟨.property (by intro h;cases h) e,.property (by intro h;cases h) e⟩
  | binding d e => exact ⟨.binding (by intro h;cases h) d e,.binding (by intro h;cases h) d e⟩
  | expressionBody f => exact ⟨.braces (by intro h;cases h) f,.braces (by intro h;cases h) f⟩
  | noHead => exact ⟨.empty (by intro h;cases h),.empty (by intro h;cases h)⟩
  | loop d h e => exact ⟨.noOf (by intro h;cases h) d h e,.noOf (by intro h;cases h) d h e⟩

def rejects (f : Fragment) (s : Text) := f.bad && decide (s = f.script)

theorem rejects_iff (f : Fragment) (s : Text) :
    rejects f s = true ↔ f.bad = true ∧ s = f.script := by
  rw [rejects,Bool.and_eq_true,decide_eq_true_eq]

theorem actual_source (ok : rejects f s = true) : Invalid .script s := by
  obtain ⟨hit,rfl⟩ := (rejects_iff f s).mp ok
  exact (syntax_failure hit).2

def Triplet (f : Fragment) :=
  Invalid f.grammar f.source ∧
  (∀ h, Objects.DynamicFunction.Prepared SmCompile.argument SmCompile.convert h
    [SmCompile.bodyValue f.source] (.ok ⟨[],f.source⟩,h)) ∧
  Invalid .script f.script ∧ SmCaught.Rejected (rejects f) f.script

theorem triplet_iff {f : Fragment} : f.bad = true ↔ Triplet f := by
  constructor
  · intro hit
    obtain ⟨ctor,script⟩ := syntax_failure hit
    exact ⟨ctor,fun h => SmCompile.preparation h _,script,
      SmCaught.rejected_iff.mp ((rejects_iff _ _).mpr ⟨hit,rfl⟩)⟩
  · intro ok
    exact ((rejects_iff _ _).mp (SmCaught.rejected_iff.mpr ok.2.2.2)).1

end JsProof.Test262.SmGenerated
