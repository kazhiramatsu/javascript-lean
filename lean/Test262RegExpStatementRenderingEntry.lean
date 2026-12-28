import Test262RegExpStatementEval
import Test262ScopeEvalInstantiation
import ObjectEvalFreshFunction

/-! The caller is an ordinary Script with one fresh result var.
Only an otherwise empty declaration may precede the literal. The
class binding is eval-local, while function declarations select
the strict eval variable record or the ordinary global record. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpStatementRendering
open Objects
open PrimitiveHome (key)
open StringScripts (World getter)
open RegExpIterator (globalId)
open RegExpStatement (Form Pair pair linked state Lexical scopes)
open EvalFreshFunction (publish Published published)

def prepare (strict : Bool) (h : World) : Form → Option World
  | .block | .classDecl _ => some h
  | .functionDecl name =>
    let (f,_,t) := pair h name true
    if strict then some t else publish globalId getter t (key name) f
  | .label .. => none

inductive Prepared (h : World) : Bool → Form → World → Prop where
  | block : Prepared h strict .block h
  | classDecl : (∃ f p, Pair h name false f p (state h (.classDecl name)) ∧ scopes h name f) →
      Prepared h strict (.classDecl name) h
  | isolated : ScopeEval.Instantiated true [[]] name .isolated →
      Pair h name true f p u → Lexical ⟨{},[]⟩ name f .mutable →
      Prepared h true (.functionDecl name) u
  | global : ScopeEval.Instantiated false [[]] name .caller →
      Pair h name true f p t → Published globalId getter t (key name) f u →
      Prepared h false (.functionDecl name) u

theorem prepared (ok : prepare strict h form = some u) : Prepared h strict form u := by
  cases form with
  | block => cases ok;exact .block
  | classDecl name => cases ok;exact .classDecl (RegExpStatement.class_binding name h)
  | label => cases ok
  | functionDecl name =>
    cases strict with
    | true =>
      change some (pair h name true).2.2 = some u at ok
      cases ok
      exact .isolated (.isolated) (linked h name true) (fun s =>
        ⟨_,_,rfl,TopLevel.read_head _ _ _ _,TopLevel.initialize_head _ _ _ _,TopLevel.read_head _ _ _ _,rfl⟩)
    | false =>
      have ready : ScopeEval.Instantiated false [[]] name .caller :=
        ScopeEval.instantiated false [[]] name
      exact .global ready (linked h name true) (published ok)

end JsProof.Test262.RegExpStatementRendering
