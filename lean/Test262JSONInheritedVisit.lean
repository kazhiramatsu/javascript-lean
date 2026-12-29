import Test262JSONInheritedSet

/-! Instrument successful deletion, then save an image immediately
before Get on that same holder. The instrumentation cannot change
the keys chosen by InternalizeJSONProperty. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONInherited
open Objects
open Values (Text)
open GeneratorMeta (V Store)
open JSONInspection (Query)
open JSONReviver (noGetters)

structure Program where
  site : Site
  literal : JSONDirect.Literal
  source : Text
  trigger : Text
  checks : List Query
  deriving Repr, Lean.ToExpr

inductive Phase where
  | ready
  | erased (i : ObjectId)
  | seen (i : ObjectId) (image : Store)

def callback (p : Program) (s : Heap Phase) (i : ObjectId) (key : Text) (v : V) :
    Option (Outcome Phase V) :=
  if key = p.trigger then do
    let .ready := s.extra | none
    let o ← s.node i
    guard ((o.own p.site.key).isSome)
    let (.normal true,t) ← Deletion.remove s i p.site.key | none
    return (.normal v,{t with extra := .erased i})
  else some (.normal v,s)

def capture (site : Site) (s : Heap Phase) (i : ObjectId) (key : Text) (t : Heap Phase) :=
  match s.extra with
  | .erased receiver =>
    if receiver = i ∧ key = site.text then
      {t with extra := Phase.seen i ⟨s.nodes,()⟩}
    else t
  | _ => t

def visit (site : Site) (s : Heap Phase) (i : ObjectId) (key : Text) :
    Option (Outcome Phase V) := do
  let (out,t) ← Objects.get noGetters s i (.string key) (.object i) s.nodes.length
  return (out,capture site s i key t)

theorem visit_get {site s i k out t} (ok : visit site s i k = some (out,t)) :
    ∃ h, Get noGetters s i (.string k) (.object i) s.nodes.length (out,h) ∧
      t.nodes = h.nodes ∧ t = capture site s i k h := by
  unfold visit at ok
  obtain ⟨⟨answer,h⟩,run,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  refine ⟨h,Objects.get_iff.mpr run,?_,rfl⟩
  unfold capture
  cases s.extra with
  | erased receiver => dsimp only; split <;> rfl
  | _ => rfl

def world (p : Program) (input : Store) : Reviver.Ops Phase :=
  { JSONReviver.ordinary input noGetters (callback p) with get := visit p.site }

theorem independent (p : Program) (input : Store) :
    Reviver.Independent (world p input) := fun _ _ _ _ _ => rfl

def clean (site : Site) (s : Heap Phase) : Option (Heap Phase) := do
  let (.normal true,t) ← Deletion.remove s site.id site.key | none
  return t

theorem cleaned {site s t} (ok : clean site s = some t) :
    Deletion.Removed s site.id site.key (.normal true,t) := by
  unfold clean at ok
  obtain ⟨⟨c,h⟩,run,eq⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal b =>
    cases b <;> cases eq
    exact Deletion.remove_iff.mp run
  | _ => cases eq

def active (site : Site) (i : ObjectId) (v : V) (image : Store) : Bool :=
  (image.node i).any fun o =>
    (o.own site.key).isNone && decide (o.prototype = some site.id) &&
      (image.node site.id).any fun parent => decide (parent.own site.key = some (.fresh v))

theorem active_get {site i v image} (ok : active site i v image = true) :
    (∃ o, image.node i = some o ∧ o.own site.key = none ∧ o.prototype = some site.id) ∧
    ∀ calls, Get calls image i site.key (.object i) 2 (.normal v,image) := by
  unfold active at ok
  cases node : image.node i with
  | none => rw [node] at ok; cases ok
  | some o =>
    rw [node] at ok
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨gone,link⟩ := Bool.and_eq_true_iff.mp left
    have clear := Option.isNone_iff_eq_none.mp gone
    have proto := of_decide_eq_true link
    cases base : image.node site.id with
    | none => rw [base] at right; cases right
    | some parent =>
      rw [base] at right
      exact ⟨⟨o,rfl,clear,proto⟩,inherited_read node clear proto base (of_decide_eq_true right)⟩

def restored (site : Site) (i : ObjectId) (v : V) (s : Heap Phase) : Bool :=
  (s.node i).any fun o => decide (o.own site.key = some (.fresh v))

def removed (site : Site) (s : Heap Phase) : Bool :=
  (s.node site.id).any fun o => (o.own site.key).isNone &&
    match site with
    | .obj _ => true
    | .arr j => decide (Arrays.lengthOf o = some (j+1,true))

end JsProof.Test262.JSONInherited
