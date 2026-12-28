import Test262ClassEvalContext
import Test262EvalScopesForms
import Test262FunctionNewConstruct
import ObjectPrototype

/-!
ES2025 PerformEval steps 6–11. Reuse the class-field evaluator's lexical arrow traversal and static feature checks. The computed key's syntax view classifies it as a SuperProperty without evaluating the assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalMeta
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)

inductive Flags where
  | plain | before | argument
  deriving Lean.ToExpr, DecidableEq

inductive Body where
  | target
  | property (x : Text)
  | computed
  | superCall (effect : Flags)
  deriving Lean.ToExpr, DecidableEq

def payload : Tokens → Option Body
  | [⟨.word "new",_⟩,⟨.dot,_⟩,⟨.word "target",_⟩,⟨.semi,_⟩] => some .target
  | [⟨.word "super",_⟩,⟨.dot,_⟩,⟨.word x,_⟩,⟨.semi,_⟩] => some (.property (ascii x))
  | [⟨.word "super",_⟩,⟨.lb,_⟩,⟨.str x,_⟩,⟨.rb,_⟩,⟨.semi,_⟩] => some (.property x)
  | ts =>
    if (take [.word "super",.lp,.rp,.semi] ts).isSome then do
      let [] ← take [.word "super",.lp,.rp,.semi] ts | none
      pure (.superCall .plain)
    else if (take [.word "executed",.eq] ts).isSome then do
      let [] ← take [.word "executed",.eq,.word "true",.semi,
        .word "super",.lp,.rp,.semi] ts | none
      pure (.superCall .before)
    else if (take [.word "super",.lp] ts).isSome then do
      let [] ← take [.word "super",.lp,.word "evaluatedArg",.eq,.word "true",.rp,.semi] ts | none
      pure (.superCall .argument)
    else do
      let [] ← take [.word "super",.lb,.word "evaluated",.eq,.word "true",.rb,.semi] ts | none
      pure .computed

def inner (text : Text) : Option Body := do payload (← AnnexConflict.rescan text)

def Recovered (text : Text) (b : Body) :=
  ∃ ts, AnnexConflict.Recovered text ts ∧ payload ts = some b

theorem recovered {text b} (ok : inner text = some b) : Recovered text b := by
  obtain ⟨ts,h,parsed⟩ := unpack ok
  exact ⟨ts,AnnexConflict.rescan_sound h,parsed⟩

inductive Frame where
  | script
  | ordinary (target : V)
  | method (home : Nat) (receiver : V)
  | derived (home : Nat) (target : V)
  deriving Lean.ToExpr, DecidableEq

def Frame.context : Frame → Classes.FieldEval.Context
  | .script => Classes.FieldEval.global
  | .ordinary _ => ⟨true,false,false,false⟩
  | .method .. => ⟨true,true,false,false⟩
  | .derived .. => ⟨true,true,true,false⟩

def Frame.newTarget : Frame → Option V
  | .script => none
  | .method .. => some .undef
  | .ordinary v | .derived _ v => some v

structure SiteInfo where
  frame : Frame
  arrows : Nat := 0
  deriving Lean.ToExpr

def SiteInfo.env (site : SiteInfo) (direct : Bool) :=
  if direct then (Classes.FieldEval.Scope.surround site.frame.context site.arrows).thisContext
  else Classes.FieldEval.global

theorem lexical (site : SiteInfo) : site.env true = site.frame.context :=
  Classes.FieldEval.Scope.lexical_this _ _

theorem independent (site : SiteInfo) :
    site.env false = Classes.FieldEval.global := rfl

def Body.leaf : Body → Classes.FieldEval.Leaf
  | .target => .newTarget
  | .property name => .superProperty name
  | .computed => .superProperty (ascii "true")
  | .superCall _ => .superCall none

def Body.syntaxView (b : Body) : Classes.FieldEval.Code :=
  ⟨decide (b = .superCall .before),.immediate b.leaf⟩

def violation (site : SiteInfo) (direct : Bool) (b : Body) :=
  Classes.FieldEval.checkSyntax (site.env direct) b.syntaxView

theorem reason_iff {site direct b r} : violation site direct b = some r ↔
    Classes.FieldEval.Contains b.syntaxView.term r ∧ (site.env direct).blocks r = true :=
  Classes.FieldEval.syntax_iff ..

theorem indirect (site : SiteInfo) (b : Body) :
    violation site false b = some b.leaf.feature := by
  cases b <;> rfl

theorem arrow (frame b n) :
    violation ⟨frame,n⟩ true b = violation ⟨frame,0⟩ true b := by
  rw [violation,violation,lexical,lexical]

theorem ordinary (v : V) (n key flag) :
    violation ⟨.ordinary v,n⟩ true .target = none ∧
      violation ⟨.ordinary v,n⟩ true (.property key) = some .superProperty ∧
      violation ⟨.ordinary v,n⟩ true (.superCall flag) = some .superCall := by
  simp only [violation,lexical]
  exact ⟨rfl,rfl,rfl⟩

theorem method (home receiver n key flag) :
    violation ⟨.method home receiver,n⟩ true (.property key) = none ∧
      violation ⟨.method home receiver,n⟩ true (.superCall flag) = some .superCall := by
  simp only [violation,lexical]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.EvalMeta
