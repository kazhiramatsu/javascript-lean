import Test262RegExpAlternativeSearch

/-! The property reference on the primitive string is resolved before
evaluating the regular expression argument. Template operands are
primitive strings and have no intervening effects. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpAlternative
open Objects
open Values (Text)
open RegExpTemplate (Frame library text Call create Created)
open StringScripts (World)
open Strings.Protocol (getV)

inductive Operation where
  | locate
  | replace (all : Bool) (template : Text)
  deriving Lean.ToExpr

def Operation.method : Operation → StringMethodLoan.Site
  | .locate => site
  | .replace all _ => RegExpTemplate.site all

def invoke (x : Frame) (s : Text) (h : World) : Operation → Option (Strings.Protocol.Result StringScripts.State)
  | .locate => search x s h
  | .replace all r =>
    Strings.Protocol.run .es2025 (RegExpTemplate.protocol x) ((Call.mk all s r).request x) h

def Replaced (x : Frame) (a : Call) (h : World) (v : Objects.Value) (t : World) :=
  Strings.Protocol.Executed .es2025 (RegExpTemplate.protocol x) (a.request x) h (.normal (some v),t) ∧
    ∃ before u, getV (RegExpTemplate.protocol x) before (a.request x) =
      some (.normal (.object StringFlags.replace),u) ∧
    RegExpSubstitution.Applied (library x) u (.object x.id)
      (text a.subject) (text a.template) (.normal v,t)

def Invoked (x : Frame) (s : Text) (h : World) (op : Operation) (v : Objects.Value) (t : World) :=
  match op with
  | .locate => Searched x s h v t
  | .replace all r => Replaced x ⟨all,s,r⟩ h v t

theorem invoked (ok : invoke x s h op = some (.normal (some v),t)) : Invoked x s h op v t := by
  cases op with
  | locate => exact searched ok
  | replace all r =>
    rw [invoke] at ok
    have ran := Strings.Protocol.run_iff.mp ok
    obtain ⟨before,fn,u,read,_,_,hit⟩ := ran.returned
    refine ⟨ran,before,u,?_⟩
    rw [RegExpTemplate.arguments] at hit
    change RegExpTemplate.dispatch x u fn (.object x.id) [text s,text r] = _ at hit
    rw [RegExpTemplate.dispatch] at hit
    split at hit
    next same => subst fn;exact ⟨read,RegExpSubstitution.applied_iff.mp hit⟩
    next => cases hit

structure Literal where
  source : Text
  flags : Text
  deriving Lean.ToExpr

structure Row where
  subject : Text
  pattern : Literal
  op : Operation
  expected : Values.Datum
  deriving Lean.ToExpr

def step (a : Row) (h : World) : Option World := do
  let u ← StringTrim.locate a.op.method h (text a.subject)
  let (x,w) ← create true a.pattern.source a.pattern.flags u
  let (.normal (some v),t) ← invoke x a.subject w a.op | none
  if v = .primitive a.expected then some t else none

def Step (a : Row) (h t : World) :=
  ∃ u x w, StringMethodLoan.Resolved a.op.method h (text a.subject) u ∧
    Created true a.pattern.source a.pattern.flags u x w ∧
    Invoked x a.subject w a.op (.primitive a.expected) t

theorem stepped (ok : step a h = some t) : Step a h t := by
  obtain ⟨u,lookup,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,w⟩,fresh,next⟩ := Assign.bind_some_iff.mp next
  obtain ⟨_,ran,last⟩ := Assign.bind_some_iff.mp next
  split at last
  next v y =>
    split at last
    next same =>
      cases last
      subst v
      exact ⟨u,x,w,StringTrim.located lookup,RegExpTemplate.created fresh,invoked ran⟩
    next => cases last
  next => cases last

end JsProof.Test262.RegExpAlternative

