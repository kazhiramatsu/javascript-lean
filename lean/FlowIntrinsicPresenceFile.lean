import FlowIntrinsicPresenceProject

/-!
Both the sample and every matching descriptor have a concrete
projection. A projection also justifies disjointness: the inherited
method cannot be masked by the slot under test. This supplies the
reverse direction from the trace theorem to the source checker.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicPresenceComposition
open Objects IntrinsicPresence IntrinsicPlans
open GeneratorMeta (V flag str key)
open IntrinsicOwn (Origin)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {h t : Heap S} {i : ObjectId}
  {p : IntrinsicPresence.Program} {d : Descriptor} {src : Origin}
  {sym : SymbolId} {vis : OwnCheck.Probe.Visible} {ops : Conversion.Operations S}

def Universal (p : IntrinsicPresence.Program) (src : Origin) :=
  ∀ {S : Type} (ops : Conversion.Operations S) (sym : SymbolId)
    (vis : OwnCheck.Probe.Visible) (h : Heap S) (i : ObjectId) (o : Object) (d : Descriptor),
      vis i p.site.key = true → h.node i = some o → o.own p.site.key = some d →
      src.shape.Matches d → Trace (assertion p ops sym vis i) h () h

theorem stable_iff : Universal p src ↔ Stable p src := by
  constructor
  · intro all S ops sym vis h i o d seen node slot shape
    exact called_iff.mp (all ops sym vis h i o d seen node slot shape)
  · intro all S ops sym vis h i o d seen node slot shape
    exact called_iff.mpr (all ops sym vis h i o d seen node slot shape)

def Success (p : IntrinsicPresence.Program) :=
  directOwner p.site.owner = true ∧
  ∃ src, IntrinsicOwn.lookup p.site = some src ∧ Universal p src ∧
    Trace (program p src.shape.sample) OwnCheck.initial () (state p.site src.shape.sample) ∧
    ∀ d, src.shape.Matches d → Trace (program p d) OwnCheck.initial () (state p.site d)

theorem success_iff : Success p ↔ Verified p := by
  constructor
  · rintro ⟨owner,src,hit,all,sample,more⟩
    exact ⟨owner,src,hit,stable_iff.mp all,projected_iff.mp sample,fun d matchD =>
      projected_iff.mp (more d matchD)⟩
  · rintro ⟨owner,src,hit,all,sample,more⟩
    exact ⟨owner,src,hit,stable_iff.mpr all,projected_iff.mpr sample,fun d matchD =>
      projected_iff.mpr (more d matchD)⟩

theorem uncaptured (project : Projected p d) : key p.api.name ≠ p.site.key := by
  intro same
  have first := project.1
  unfold Inherited at first
  rw [same] at first
  have own : Search (state p.site d) receiver p.site.key 2 (some ⟨receiver,d⟩) :=
    .own (stored p.site d).1 (stored p.site d).2
  cases first.deterministic own

theorem expected (project : Projected p d) :
    OwnCheck.Probe.answer p.api (some d) = p.expected := by
  have conv : OwnCheck.Probe.Keyed OwnCheck.ops OwnCheck.toPrimitive
      (state p.site d) (str p.site.property) (.normal p.site.key,state p.site d) :=
    OwnCheck.Probe.toKey_iff.mp rfl
  have result := OwnCheck.Probe.object_result (api := p.api) (visible := OwnCheck.visible)
    rfl conv (stored p.site d).1
  rw [(stored p.site d).2] at result
  have eq := result.unique project.2
  have flags {x y : Bool} (e : (Objects.Completion.normal (flag x)) = .normal (flag y)) :
      x = y := by cases e; rfl
  exact flags (congrArg Prod.fst eq)

theorem check_iff : check p = true ↔ Success p := by
  refine ⟨fun ok => success_iff.mpr (verified ok),?_⟩
  intro ok
  obtain ⟨owner,src,hit,_,sample,_⟩ := success_iff.mp ok
  rw [check,hit]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨owner,decide_eq_true (uncaptured sample)⟩,decide_eq_true (expected sample)⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Success p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ IntrinsicPresence.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right' (and_congr_right' success_iff)

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : IntrinsicPresence.Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,check_iff.mp accepted⟩

end JsProof.Test262.IntrinsicPresenceComposition
