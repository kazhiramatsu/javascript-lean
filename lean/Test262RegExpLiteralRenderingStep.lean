import ObjectRegExpRenderingChoice
import Test262RegExpQuoteRun

/-! Re-use the existing intrinsic construction and inherited
source-getter rules. Two admitted policies recompile to the same
Code. Diagnostics are confined to the flag-free literal fragment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLiteralRendering
open Objects
open Values (Text)
open RegExpCore (Code)
open RegExpDisplay (Original Render)
open RegExpQuotation (Implementation Same Admitted wrap)
open RegExpRenderingChoice (unchanged escaped)
open StringScripts (World)
open RegExpQuote (origin Origin formed)

def family : RegExpQuote.Family Code :=
  ⟨fun s f => if f = [] then RegExpRenderingChoice.parse (wrap s []) else none,
    RegExpQuote.layout⟩

def admitted (impl : Implementation Code) (x : Original) (p : Code) :=
  Strings.allowed (impl.render x) && Strings.allowed (impl.program x) &&
    decide (impl.parse (impl.program x) = some p)

theorem correct (ok : admitted impl x p = true) : Admitted Same impl x p p := by
  obtain ⟨size,parsed⟩ := Bool.and_eq_true_iff.mp ok
  exact RegExpQuotation.admitted Same _ _ (Same.refl _) size (of_decide_eq_true parsed)

inductive Branch where
  | assertion
  | guarded (message : Text)
  deriving Lean.ToExpr

structure Row where
  directEval : Option Text
  pattern : Text
  expected : Text
  branch : Branch
  deriving Lean.ToExpr

def Row.original (r : Row) : Original := ⟨r.pattern,[]⟩
def Row.literal (r : Row) : RegExpNameCreate.Source := ⟨true,r.pattern,some []⟩
def Row.answer (r : Row) (display : Render) := display r.original

def Row.allowed (r : Row) :=
  Strings.allowed r.expected && match r.branch with
  | .assertion => true
  | .guarded message => Strings.allowed message

def Row.enabled (r : Row) (p : Code) : Prop :=
  match r.directEval with
  | none => True
  | some text => text = wrap r.pattern [] ∧
      unchanged.evaluate (fun _ => true) text = some p

def Row.input (r : Row) := r.directEval.all (fun t => decide (t = wrap r.pattern []))

theorem enabled {r : Row} (bound : r.input = true)
    (ok : Admitted Same unchanged r.original p p) : r.enabled p := by
  unfold Row.input at bound
  unfold Row.enabled
  cases arg : r.directEval with
  | none => trivial
  | some text =>
    rw [arg] at bound
    have same : text = wrap r.pattern [] := of_decide_eq_true bound
    exact ⟨same,by rw [same];exact (ok.policy _).mpr rfl⟩

def step (h : World) (r : Row) : Option World := do
  let (p,t) ← origin family r.literal h
  if r.allowed && r.input && admitted unchanged r.original p &&
    admitted escaped r.original p && decide (r.answer unchanged.render = r.expected) then
    return t
  else none

structure Step (h : World) (r : Row) (t : World) : Prop where
  allowed : r.allowed = true
  evaluated : ∃ p, r.enabled p ∧ Origin family r.literal h p t ∧
    Admitted Same unchanged r.original p p ∧ Admitted Same escaped r.original p p
  direct : r.answer unchanged.render = r.expected

theorem stepped (ok : step h r = some t) : Step h r t := by
  obtain ⟨⟨p,u⟩,made,last⟩ := Assign.bind_some_iff.mp ok
  dsimp only at last
  split at last
  next yes =>
    cases last
    obtain ⟨a,eq⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨b,alternate⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨c,direct⟩ := Bool.and_eq_true_iff.mp b
    obtain ⟨good,bound⟩ := Bool.and_eq_true_iff.mp c
    exact ⟨good,⟨p,enabled bound (correct direct),formed made,correct direct,correct alternate⟩,
      of_decide_eq_true eq⟩
  next => cases last

theorem getter (ok : Step h r t) :
    ∃ i, h.node i = none ∧ t.node i = some StringFlags.literal ∧
      ∀ render, Get (RegExpDisplay.calls StringFlags.prototype RegExpSource.fn
        (RegExpQuote.slots i r.literal) render StringScripts.getter) t i
          RegExpConstructor.sourceKey (.object i) 3
            (.normal (.primitive (.text (r.answer render))),t) := by
  obtain ⟨_,_,made,_⟩ := ok.evaluated
  obtain ⟨x,built,_,read⟩ := made.first
  exact ⟨x.id,built.fresh,built.object,read⟩

end JsProof.Test262.RegExpLiteralRendering
