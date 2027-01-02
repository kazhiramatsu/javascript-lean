import FlowSwitchScopeCell
import FlowTryCaseBlockRun
import Test262SwitchScopeFrame

/-!
Evaluate the discriminant outside the switch. Then allocate one site
for every selector and body of this execution. Each lexical initializer
checks both allocation and absence of an earlier write to that slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.SwitchScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Values (Datum Text)
open SwitchScope (Store Site Env Addr)
variable {s t : Store} {site : Site} {src : Text} {name : String}
open SwitchScope (V Stmt)
variable {v : V} {r : TryFlow.Result V} {b : SwitchScope.Block}

def before (site : Site) : Option Text → Code Store Unit
  | none => .done ()
  | some code => direct site code

theorem before_eq (site : Site) (source : Option Text) (s : Store) :
    store (before site source) s = SwitchScope.before site source s := by
  cases source with
  | none => rfl
  | some => exact direct_eq ..

def capture (site : Site) (name : String) : Code Store V :=
  .read fun s => .write (s.capture name site) (.done (.object s.saved.length))

def expression (site : Site) : SwitchScope.Expr → Code Store V
  | .literal v => .done (.primitive v)
  | .save source name last =>
    (before site source).bind fun _ =>
    (capture site name).bind fun fn => .done (last.map Objects.Value.primitive |>.getD fn)

theorem expression_eq (site : Site) (x : SwitchScope.Expr) (s : Store) :
    effect (expression site x) s = x.eval site s := by
  cases x with
  | literal => rfl
  | save source name last =>
    rw [expression,resume,before_eq,SwitchScope.Expr.eval]
    apply continue_eq; intro t
    cases last <;> rfl

def selector (site : Site) (input : V) (expr : SwitchScope.Expr) :
    Code Store (Except V Bool) :=
  (expression site expr).bind fun v => .done (.ok (GeneratorMeta.strict input v))

theorem tests (site : Site) (input : V) :
    CaseBlockComposition.Tests (selector site input) (SwitchScope.selector site input) := by
  intro e s
  rw [selector,sequence,expression_eq,SwitchScope.selector]; rfl

def statement (site : Site) : Stmt → Code Store (Option V)
  | .save name => (capture site name).bind fun v => .done (some v)
  | .letX d =>
    match site with
    | .lexical i => .read fun s =>
      insist (i < s.next && (SwitchScope.lookup i s.slots).isNone) <|
        .write (s.initialize i d) (.done none)
    | _ => .blocked "no lexical x"
  | .varX d =>
    match site with
    | .block => .read fun s => .write (s.write d) (.done none)
    | _ => .blocked "not a var-only block"
  | .varF => .done none

theorem statement_eq (site : Site) (a : Stmt) (s : Store) :
    effect (statement site a) s = a.eval site s := by
  cases a with
  | letX =>
    cases site with
    | lexical => rw [statement,SwitchScope.Stmt.eval,effect,test]; rfl
    | _ => rfl
  | varX => cases site <;> rfl
  | _ => rfl

def statements (site : Site) : List Stmt → Option V → TryFlowComposition.Block Store V
  | [],prior => .done (.normal prior)
  | a::rest,prior => (statement site a).bind fun value => statements site rest (value.or prior)

theorem statements_eq (site : Site) (as : List Stmt) (prior : Option V) :
    TryFlowComposition.Implements (statements site as prior) (SwitchScope.sequence site as prior) := by
  induction as generalizing prior with
  | nil => intro s; rfl
  | cons a as ih =>
    intro s
    rw [statements,sequence,statement_eq,SwitchScope.sequence]
    apply continue_eq; rintro ⟨x,t⟩
    exact ih _ t

def enter (lexical : Bool) : Code Store Site :=
  if lexical then .read fun s => .write {s with next := s.next+1} (.done (.lexical s.next))
  else .done .block

theorem enter_eq (lexical : Bool) (s : Store) :
    effect (enter lexical) s = some (s.openBlock lexical) := by cases lexical <;> rfl

def evaluate (b : SwitchScope.Block) : TryFlowComposition.Block Store V :=
  (expression .global b.discriminant).bind fun input =>
  (enter b.lexical).bind fun site =>
    CaseBlockComposition.run .undef (selector site input) (fun xs => statements site xs none) b.cs

theorem evaluate_eq (b : SwitchScope.Block) (s : Store) :
    effect (evaluate b) s = b.evaluate s := by
  rw [evaluate,sequence,expression_eq,SwitchScope.Block.evaluate]
  apply continue_eq; rintro ⟨x,t⟩
  rw [sequence,enter_eq]
  dsimp only
  cases t.openBlock b.lexical with
  | mk site u =>
    exact CaseBlockComposition.run_eq (tests site x) (fun a => statements_eq site a none) _ _ u

theorem evaluate_iff : Trace (evaluate b) s r t ↔ SwitchScope.Executed b s (r,t) := by
  rw [Trace,trace_iff,evaluate_eq,SwitchScope.evaluate_iff]

theorem fresh (ran : Trace (evaluate b) s r t) (h : SwitchScope.Fresh s) :
    SwitchScope.Fresh t :=
  (evaluate_iff.mp ran).fresh h

end JsProof.Test262.SwitchScopeComposition
