import Test262RegExpTextFunction

/-! The arrow has two formal parameters and a template with two
substitutions. Resolve each identifier against those bindings separately.
This subset uses only primitive substitutions. No lookup can invoke
a getter, and conversion uses the same ToString codec as the regexp. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextArrow
open Objects
open StringScripts (State World operations codec)
open Values (Text Number Datum)
open RegExpBorrowedText (Local local_binding)

structure Arrow where
  first : String
  second : String
  template : RegExpTextScan.Template
  deriving Lean.ToExpr

def Arrow.visible (a : Arrow) (name : String) :=
  decide (name = a.first ∨ name = a.second)

def Arrow.get (a : Arrow) (x y : Datum) (name : String) : Option Datum :=
  if name = a.first then some x else if name = a.second then some y else none

def Lookup (a : Arrow) (x y : Datum) (name : String) (d : Datum) :=
  (name = a.first ∧ d = x) ∨ (name = a.second ∧ name ≠ a.first ∧ d = y)

theorem lookup (ok : Arrow.get a x y name = some d) : Lookup a x y name d := by
  unfold Arrow.get at ok
  split at ok
  next first => cases ok;exact .inl ⟨first,rfl⟩
  next other =>
    split at ok
    next second => cases ok;exact .inr ⟨second,other,rfl⟩
    next => cases ok

def unit (a : Arrow) (x y : Datum) (name : String) : Option Text := do
  let v ← a.get x y name
  let .normal s ← codec.asText (.primitive v) | none
  return s

def Substitution (a : Arrow) (x y : Datum) (name : String) (h : World) (s : Text) :=
  ∃ d, Lookup a x y name d ∧
    Strings.Coerced operations h (.primitive d) .string codec.asText (.normal s,h)

theorem substitution (h : World) (ok : unit a x y name = some s) :
    Substitution a x y name h s := by
  obtain ⟨v,pick,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨out,rendered,done⟩ := Assign.bind_some_iff.mp tail
  cases out with
  | normal value =>
    cases done
    exact ⟨v,lookup pick,.value (Conversion.Exotic.run_iff.mp rfl) rendered⟩
  | _ => cases done

def fill (a : Arrow) (p q : Text) :=
  let t := a.template
  t.left ++ p ++ t.middle ++ q ++ t.right

def render (a : Arrow) (x y : Datum) : Option Text := do
  let p ← unit a x y a.template.first
  let q ← unit a x y a.template.second
  let s := fill a p q
  guard (Strings.allowed s)
  return s

structure Rendered (a : Arrow) (x y : Datum) (h : World) (s : Text) : Prop where
  first : Local a.first (.primitive x)
  second : Local a.second (.primitive y)
  valid : Text.Representable s
  result : ∃ p q, Substitution a x y a.template.first h p ∧
    Substitution a x y a.template.second h q ∧ s = fill a p q

theorem rendered (h : World) (ok : render a x y = some s) :
    Rendered a x y h s := by
  obtain ⟨p,left,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨q,right,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨_,valid,done⟩ := Assign.bind_some_iff.mp tail
  cases done
  unfold guard at valid
  split at valid
  next good =>
    exact ⟨local_binding _ _,local_binding _ _,Strings.allowed_iff.mp good,
      p,q,substitution h left,substitution h right,rfl⟩
  next => cases valid

def invoke (a : Arrow) (h : World) :
    Objects.Value → List Objects.Value → Option (Outcome State Objects.Value)
  | .primitive .undef,[.primitive (.text value),.primitive (.number index),
      .primitive (.text _)] => do
    let result ← render a (.text value) (.number index)
    return (.normal (.primitive (.text result)),h)
  | _,_ => none

theorem invoked (ok : invoke a h self args = some out) :
    ∃ (value : Text) (index : Number) (input s : Text), self = .undef ∧
      args = [.primitive (.text value),.primitive (.number index),.primitive (.text input)] ∧
      Rendered a (.text value) (.number index) h s ∧
      out = (.normal (.primitive (.text s)),h) := by
  unfold invoke at ok
  split at ok
  next v i subject =>
    obtain ⟨s,got,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨v,i,subject,s,rfl,rfl,rendered h got,rfl⟩
  next => cases ok

end JsProof.Test262.RegExpTextArrow
