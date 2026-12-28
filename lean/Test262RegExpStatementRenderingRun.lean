import Test262RegExpStatementRenderingRealm

/-! A conditional result, never unconditional positive coverage.
Both permitted renderings operate on the same post-eval heap. The
first two assertions hold irrespective of that choice and the last
one succeeds exactly when the original spelling is returned. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpStatementRendering
open Objects
open Values (Text)
open StringScripts (World getter)
open StringFlags (Realm)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch (Lookup)
open RegExpQuote (evalRef)
open RegExpContext (Literal)
open RegExpDisplay (Render)
open RegExpQuotation (wrap)
open RegExpStatement (Form)

structure Program where
  target : String
  input : Text
  flags : Text
  wanted : Text
  deriving Lean.ToExpr

def localBinding (h : World) (name : String) :=
  (h.node globalId).bind (·.own (key name))

def retention (strict : Bool) (h t : World) : Form → Bool
  | .block => true
  | .classDecl name => decide (localBinding t name = none)
  | .functionDecl name =>
    decide (localBinding t name = if strict then none else some (.fresh (.object h.nodes.length)))
  | .label .. => false

def run (strict : Bool) (a : Program) : Option Bool := do
  let p ← readScript a.input
  let h ← GlobalVar.introduce globalId initial (key a.target)
  if evalRef.check h then
    let (q,i,r) ← call strict p h
    let t ← GlobalVar.place globalId r.heap (key a.target) (.object i)
    let x := original p
    return ((retention strict h t p.first && observe a.target {r with heap := t} i x q a.flags) &&
      (valid direct x q && valid hex x q)) &&
      decide (wrap x.pattern x.flags = a.wanted ∧ wrap (hex x) x.flags ≠ a.wanted)
  else none

def check (a : Program) :=
  decide (run false a = some true) && decide (run true a = some true)

def Verified (strict : Bool) (a : Program) :=
  ∃ p h q i r t,
    GlobalVar.Introduced globalId strict initial (key a.target) h ∧
    evalRef.Read h ∧ Performed strict a.input p h q i r ∧
    GlobalVar.Placed globalId getter strict r.heap (key a.target) (.object i) t ∧
    retention strict h t p.first = true ∧
    Observed a.target {r with heap := t} i (original p) q a.flags ∧
    Choices (original p) q a.wanted

theorem diagnosed (ok : run strict a = some true) : Verified strict a := by
  obtain ⟨p,input,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨h,introVar,more⟩ := Assign.bind_some_iff.mp rest
  split at more
  next entered =>
    obtain ⟨⟨q,i,r⟩,done,later⟩ := Assign.bind_some_iff.mp more
    obtain ⟨t,stored,hit⟩ := Assign.bind_some_iff.mp later
    obtain ⟨checks,equal⟩ := Bool.and_eq_true_iff.mp (Option.some.inj hit)
    obtain ⟨world,pair⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨unchanged,seen⟩ := Bool.and_eq_true_iff.mp world
    obtain ⟨plain,escaped⟩ := Bool.and_eq_true_iff.mp pair
    obtain ⟨raw,different⟩ := of_decide_eq_true equal
    exact ⟨p,h,q,i,r,t,GlobalVar.introduced introVar strict,Lookup.read entered,
      performed input done,GlobalVar.placed getter stored strict,unchanged,observed seen,
      choices plain escaped raw different⟩
  next => cases more

theorem verified (ok : check a = true) (strict : Bool) : Verified strict a := by
  obtain ⟨sloppy,exactMode⟩ := Bool.and_eq_true_iff.mp ok
  cases strict with
  | false => exact diagnosed (of_decide_eq_true sloppy)
  | true => exact diagnosed (of_decide_eq_true exactMode)

def answer (p : RegExpStatement.Program) (render : Render) :=
  RegExpRecompile.Projection.display.value render (original p)

theorem outcomes (ok : Verified strict a) :
    ∃ p, readScript a.input = some p ∧
      answer p direct = a.wanted ∧ answer p hex ≠ a.wanted ∧
      (∀ render, answer p render = a.wanted ↔ render (original p) = p.pattern.pattern) := by
  obtain ⟨p,_,q,_,_,_,_,_,performed,_,_,saw,choice⟩ := ok
  have view (r : Render) : answer p r = wrap (r (original p)) (original p).flags := by
    rw [answer,RegExpRecompile.Projection.value,saw.canonical]
    rfl
  refine ⟨p,performed.parsed,?_,?_,?_⟩
  · rw [view];exact choice.succeeds
  · rw [view];exact choice.fails
  · intro render
    rw [view]
    exact choice.iff_source render

end JsProof.Test262.RegExpStatementRendering
