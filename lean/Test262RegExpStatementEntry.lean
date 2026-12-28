import Test262RegExpStatementShape
import Test262BlockAbruptSequence

/-! ECMA-262 (2025) §§14.2.2, 14.13.3, 15.7.14, 16.1.7.
A top-level function is created by declaration instantiation.
An empty class uses a mutable outer lexical binding and its own
immutable inner name. Neither declaration supplies a statement value. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpStatement
open Objects
open PrimitiveHome (key)
open RegExpIterator (globalId)
open StringScripts (World getter)
open TryFlow (Action)

inductive Form where
  | block
  | label (name : String) (n : Nat)
  | functionDecl (name : String)
  | classDecl (name : String)
  deriving Lean.ToExpr

def prepare (h : World) : Form → Option World
  | .functionDecl name =>
    let (f,_,u) := pair h name true
    GlobalVar.bindFunction globalId u (key name) f
  | _ => some h

inductive Prepared (h : World) : Form → World → Prop where
  | block : Prepared h .block h
  | label : Prepared h (.label name n) h
  | functionDecl : Pair h name true f p u →
      GlobalVar.FunctionBound globalId getter u (key name) f t →
      Prepared h (.functionDecl name) t
  | classDecl : Prepared h (.classDecl name) h

theorem prepared (ok : prepare h start = some t) : Prepared h start t := by
  cases start with
  | block => cases ok;exact .block
  | label => cases ok;exact .label
  | functionDecl name =>
    have bound := GlobalVar.functionBound getter ok
    exact .functionDecl (linked h name true) bound
  | classDecl => cases ok;exact .classDecl

def Lexical (env : TopLevel.Env) (name : String) (f : Nat) (kind : TopLevel.Kind) :=
  ∀ strict, ∃ a b, env.declare (.script strict) (key name) kind = some a ∧
    a.read (.script strict) (key name) = none ∧
    a.initialize (key name) (.object f) = some b ∧
    b.read (.script strict) (key name) = some (.object f) ∧ b.target = env.target

def scopes (h : World) (name : String) (f : Nat) :=
  Lexical ⟨(h.node globalId).getD {},[]⟩ name f .mutable ∧
  Lexical ⟨{},[]⟩ name f .constant

theorem scoped_names (h : World) (name : String) (f : Nat) : scopes h name f := by
  constructor <;> intro strict <;> exact ⟨_,_,rfl,TopLevel.read_head _ _ _ _,
    TopLevel.initialize_head _ _ _ _,TopLevel.read_head _ _ _ _,rfl⟩

def state (h : World) : Form → World
  | .classDecl name => (pair h name false).2.2
  | _ => h

def prior : Form → Option Objects.Value
  | .label _ n => some (.primitive (.number (.ofNat n)))
  | _ => none

abbrev Act := Action World Objects.Value

def lead : Form → Act
  | .block => TryFlow.empty
  | .label _ n => TryFlow.value (.primitive (.number (.ofNat n)))
  | .functionDecl _ => TryFlow.empty
  | .classDecl name => fun h => some (.normal none,(pair h name false).2.2)

theorem leading (start : Form) (h : World) :
    lead start h = some (.normal (prior start),state h start) := by cases start <;> rfl

theorem class_binding (name : String) (h : World) :
    ∃ f p, Pair h name false f p (state h (.classDecl name)) ∧ scopes h name f :=
  ⟨_,_,linked h name false,scoped_names _ _ _⟩

def directive : Bool → Act
  | true => TryFlow.value (GeneratorMeta.str "use strict")
  | false => TryFlow.empty

end JsProof.Test262.RegExpStatement
