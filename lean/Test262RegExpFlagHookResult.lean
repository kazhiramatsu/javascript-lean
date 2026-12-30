import Test262RegExpFlagHookProbe
import Test262StringTrimRealm
import ObjectStringSearchPlan

/-! Compare the captured Boolean with a separately evaluated
String.prototype.includes, allowing a logical negation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpFlagHook
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpLiveCursor (Names Placed place placed result construct Constructed constructed)
open RegExpExecArguments (read saw Saw)
open RegExpMatchReject (put written)

def includes : StringMethodLoan.Site :=
  ⟨key "includes",RegExpLiveCursor.initial.nodes.length⟩

def initial : World :=
  let h := RegExpLiveCursor.initial
  let o := (h.node 13).getD {}
  ((h.setNode 13 (o.put includes.key (BoxedBrand.link includes.id))).allocate
    (proto functionPrototype)).2

structure Program where
  names : Names
  flags : List Text
  pattern : Text
  initialValue : Bool
  hook : Body
  before : Bool
  input : Text
  query : Text
  negate : Bool
  deriving Lean.ToExpr

def outcome (p : Program) (b : Bool) := bool (if p.negate then !b else b)

def finish (p : Program) (f : Text) (h : World) : Option World := do
  let (v,u) ← StringMutation.read h globalId (key p.names.result)
  if (result p.names.flag (text f)).check u then
    let z ← StringTrim.locate includes u (text f)
    let ⟨.normal (.flag b),t,_⟩ ← Strings.Search.includes.run StringScripts.operations z
      (text f) [text p.query] | none
    if v = outcome p b then some t else none
  else none

def Finished (p : Program) (f : Text) (h t : World) :=
  ∃ v u z b events, Get StringScripts.getter h globalId (key p.names.result) (.object globalId) 3
    (.normal v,u) ∧ (result p.names.flag (text f)).Read u ∧
    StringMethodLoan.Resolved includes u (text f) z ∧
    Strings.Executes StringScripts.operations z
      (Strings.Search.includes.plan (text f) [text p.query])
      ⟨.normal (.flag b),t,events⟩ ∧ v = outcome p b

theorem finished (ok : finish p f h = some t) : Finished p f h t := by
  unfold finish at ok
  obtain ⟨⟨v,u⟩,actual,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next read =>
    obtain ⟨z,method,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,ran,tail⟩ := Assign.bind_some_iff.mp rest
    split at tail
    next =>
      split at tail
      next eq =>
        cases tail
        exact ⟨v,u,z,_,_,StringMutation.read_iff.mp actual,Lookup.read read,
          StringTrim.located method,Strings.run_iff.mp ran,eq⟩
      next => cases tail
    next => cases tail
  next => cases rest

end JsProof.Test262.RegExpFlagHook
