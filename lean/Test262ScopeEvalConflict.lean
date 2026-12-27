import Test262ScopeEvalSyntax

/-!
The lexical record containing the let binding intervenes between the
fresh eval lexical record and the caller's variable record. The syntax
exception here occurs after successful parsing of the inner Script.
Abrupt propagation is independent of the post-eval continuation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ScopeEval
open Values Objects

def Conflict.interval (p : Conflict) : Interval := [[],[p.localName]]

def Conflict.failure (p : Conflict) (strict : Bool) : Option Inner.Declaration := do
  let plan ← perform strict p.interval p.text
  match plan.place with
  | .syntaxError => some plan.declaration
  | _ => none

theorem caused {p : Conflict} {strict d} (failure : p.failure strict = some d) :
    Performed strict p.interval p.text ⟨d,.syntaxError⟩ := by
  rw [Conflict.failure] at failure
  obtain ⟨⟨decl,place⟩,ran,ok⟩ := Defaults.splitBind failure
  cases place with
  | syntaxError => cases ok; exact performed ran
  | isolated | caller => cases ok

theorem name_clash {x y : String} (hit : Clash x [[],[y]]) : x = y := by
  cases hit with
  | here bad => cases bad
  | outer step =>
    cases step with
    | outer bad => cases bad
    | here binding =>
      cases binding with
      | head => rfl
      | tail _ bad => cases bad

theorem origin {p : Conflict} {strict d} (failure : p.failure strict = some d) :
    Inner.Parsed p.text d ∧ strict = false ∧ d.name = p.localName := by
  obtain ⟨parsed,sloppy,hit⟩ := error_evidence (caused failure)
  exact ⟨parsed,sloppy,name_clash hit⟩

theorem strict_no_failure (p : Conflict) : p.failure true = none := by
  cases ok : p.failure true with
  | none => rfl
  | some d => cases (origin ok).2.1

theorem fails_iff {p : Conflict} {strict d} : p.failure strict = some d ↔
    Inner.parse p.text = some d ∧ strict = false ∧ d.name = p.localName := by
  constructor
  · intro failed
    obtain ⟨_,sloppy,localName⟩ := origin failed
    rw [Conflict.failure] at failed
    obtain ⟨⟨decl,place⟩,seen,ok⟩ := Defaults.splitBind failed
    rw [perform] at seen
    obtain ⟨result,parsed,returned⟩ := Defaults.splitBind seen
    cases place with
    | syntaxError =>
      cases ok
      have equal : result = decl := congrArg Plan.declaration (Option.some.inj returned)
      exact ⟨equal ▸ parsed,sloppy,localName⟩
    | isolated | caller => cases ok
  · rintro ⟨parsed,rfl,same⟩
    have hit : Clash d.name p.interval :=
      .outer (.here (by rw [same]; exact .head []))
    have step : perform false p.interval p.text = some ⟨d,.syntaxError⟩ := by
      rw [perform,parsed]
      change some (Plan.mk d (instantiate false p.interval d.name)) = _
      rw [instantiate,clash_iff.mpr hit]
      rfl
    rw [Conflict.failure,step]
    rfl

abbrev ObjectStore := DescriptorScripts.Store
abbrev Effect (α : Type) := Outcome DescriptorScripts.State α
abbrev Callback := Objects.Value → ObjectStore → Option (Effect Objects.Value)

def callback (p : Conflict) (strict : Bool) (h : ObjectStore) (proto : ObjectId)
    (after : Callback) : Option (Effect Objects.Value) := do
  let _ ← p.failure strict
  Outcome.bind (EvalErrors.syntaxException h proto) after

def Caught (p : Conflict) (strict : Bool) : Prop :=
  ∀ (h : ObjectStore) (proto : ObjectId) (after : Callback),
    ∃ t o, callback p strict h proto after = some (.throwValue (.object h.nodes.length),t) ∧
      t.node h.nodes.length = some o ∧ o.prototype = some proto ∧
      ∀ i old, h.node i = some old → t.node i = some old

theorem caught {p : Conflict} {strict d} (failure : p.failure strict = some d) :
    Caught p strict := by
  intro h proto after
  let ex : Object := {prototype := some proto}
  refine ⟨(h.allocate ex).2,ex,?_,Heap.node_allocate h ex,rfl,?_⟩
  · rw [callback,failure]; rfl
  · intro i o node
    exact Heap.allocate_preserves node ex
end JsProof.Test262.ScopeEval
