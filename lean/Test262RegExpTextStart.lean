import Test262RegExpTextRealm

/-! One argument of String.fromCharCode is an exact natural
Number. Bind the resulting singleton UTF-16 string in a Script
var. Actual and expected operands both read the heap at their
respective points of evaluation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpText
open Objects
open Values (Text Number)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open StringScripts (World getter)
open RegExpMatch (Resolved resolve resolved)

structure Binding where
  name : String
  n : Nat
  deriving Lean.ToExpr

def declare (b : Binding) : Option World := do
  let h ← GlobalVar.introduce globalId initial (key b.name)
  if b.n ≤ 2^53 ∧ resolve h path then
    let s ← Strings.Series.fromCode (.ofNat b.n)
    GlobalVar.place globalId h (key b.name) (.primitive (.text s))
  else none

structure Declared (b : Binding) (t : World) : Prop where
  exact : (Number.ofNat b.n).finiteUnits = some (false,b.n * 2^1074)
  produced : Strings.Series.fromCode (.ofNat b.n) = some [b.n % 65536]
  stored : ∃ h, (∀ strict, GlobalVar.Introduced globalId strict initial (key b.name) h) ∧
    Resolved h path ∧ ∀ strict, GlobalVar.Placed globalId getter strict h (key b.name)
      (.primitive (.text [b.n % 65536])) t

theorem declared (ok : declare b = some t) : Declared b t := by
  obtain ⟨h,one,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next ready =>
    obtain ⟨s,call,stored⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨exact,content⟩ := Strings.Protocol.Pair.unit b.n ready.1
    cases Option.some.inj (content.symm.trans call)
    exact ⟨exact,content,h,GlobalVar.introduced one,resolved ready.2,
      GlobalVar.placed getter stored⟩
  next => cases rest

inductive Input where
  | literal (value : Text)
  | named (name : String)
  deriving Lean.ToExpr

def value (h : World) : Input → Option Text
  | .literal s => some s
  | .named n => do
    let (.primitive (.text s),_) ← StringMutation.read h globalId (key n) | none
    return s

inductive Evaluated (h : World) : Input → Text → Prop
  | literal : Evaluated h (.literal s) s
  | named : Get getter h globalId (key n) (.object globalId) 3
      (.normal (.primitive (.text s)),h) → Evaluated h (.named n) s

theorem evaluated (ok : value h arg = some s) : Evaluated h arg s := by
  cases arg with
  | literal => cases ok;exact .literal
  | named =>
    obtain ⟨⟨v,t⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    have keep := RegExpExecReuse.preserved hit
    subst t
    cases v with
    | primitive d =>
      cases d <;> cases done
      exact .named (StringMutation.read_iff.mp hit)
    | _ => cases done

end JsProof.Test262.RegExpText
