import Test262StringSplitEvalRealm

/-! Each nested expression evaluates one static split call. A lexical
reference selects the already decoded literal. A pristine split clones
it without exposing either identity to the observer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 4400000
namespace JsProof.Test262.StringSplitEval
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open RegExpModifier (Source createRx entered Entered)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpSymbolSplit (clone ops)
open RegExpTemplate (text)

inductive Selector where
  | plain (d : Datum)
  | regexp (raw : Text)
  | named
  deriving Repr, Lean.ToExpr

structure Call where
  subject : Text
  selector : Selector
  limit : Datum
  deriving Repr, Lean.ToExpr

def run (saved : Text) (c : Call) : Option (ObjectId × World) :=
  match c.selector with
  | .plain d => do
    let (xs,t) ← StringSplit.apply StringSplit.initial (text c.subject) (.plain d) c.limit
    StringSplit.create t xs
  | .regexp p => invoke c.subject p c.limit
  | .named => invoke c.subject saved c.limit

inductive Ran (saved : Text) (c : Call) (i : ObjectId) (h : World) : Prop where
  | plain : c.selector = .plain d →
      StringSplit.Applied StringSplit.initial (text c.subject) (.plain d) c.limit xs t →
      StringSplit.Created t xs i h → Ran saved c i h
  | regexp : c.selector = .regexp p → Invoked c.subject p c.limit i h → Ran saved c i h
  | named : c.selector = .named → Invoked c.subject saved c.limit i h → Ran saved c i h

theorem ran (ok : run saved c = some (i,h)) : Ran saved c i h := by
  unfold run at ok
  split at ok
  next d sel =>
    obtain ⟨⟨xs,t⟩,first,fresh⟩ := Assign.bind_some_iff.mp ok
    exact .plain sel (StringSplit.applied first) (StringSplit.created fresh)
  next p sel => exact .regexp sel (invoked ok)
  next sel => exact .named sel (invoked ok)

end JsProof.Test262.StringSplitEval
