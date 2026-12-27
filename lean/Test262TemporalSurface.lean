import Test262TemporalAPI
import Test262IntrinsicVerifyRead
import Test262PropertyResults
import Test262ConstantProbe

/-!
The namespace and Now are ordinary objects. A prototype's constructor
points at the same function that names its family in the namespace.
The constructor's prototype property is frozen. All @@toStringTag slots
are non-writable and configurable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.TemporalSurface
open Objects
open GeneratorMeta (V key str ascii)
open IntrinsicVerify (Fields Expected)

def family (x : String) : Bool :=
  TemporalAPI.constructors.any (fun m => decide (m.key = x))

theorem registered {x : String} (ok : family x = true) :
    ∃ c, c ∈ TemporalAPI.constructors ∧ c.key = x := by
  suffices ∀ ms : Properties.Table, ms.any (fun m => decide (m.key = x)) = true →
      ∃ c, c ∈ ms ∧ c.key = x from this _ ok
  intro ms
  induction ms with
  | nil => intro h; cases h
  | cons m ms ih =>
    rw [List.any_cons,Bool.or_eq_true,decide_eq_true_eq]
    rintro (hit | tail)
    · exact ⟨m,.head _,hit⟩
    · obtain ⟨c,mem,key⟩ := ih tail
      exact ⟨c,.tail _ mem,key⟩

inductive Host where
  | root
  | now
  | prototype (owner : String)
  deriving Lean.ToExpr

def Host.admitted : Host → Bool
  | .prototype x => family x
  | _ => true

def Host.label : Host → Values.Text
  | .root => ascii "Temporal"
  | .now => ascii "Temporal.Now"
  | .prototype x => ascii "Temporal." ++ ascii x

inductive Site where
  | global
  | clock
  | prototype (owner : String)
  | constructorLink (owner : String)
  | tag (host : Host)
  deriving Lean.ToExpr

def Site.admitted : Site → Bool
  | .global | .clock => true
  | .prototype x | .constructorLink x => family x
  | .tag host => host.admitted

def Site.attr : Site → Key
  | .global => key "Temporal"
  | .clock => key "Now"
  | .prototype _ => key "prototype"
  | .constructorLink _ => key "constructor"
  | .tag _ => .symbol 0

def Site.writable : Site → Bool
  | .prototype _ | .tag _ => false
  | _ => true

def Site.configurable : Site → Bool
  | .prototype _ => false
  | _ => true

def Site.original (s : Site) (identity : ObjectId) : V :=
  match s with
  | .tag host => .primitive (.text host.label)
  | _ => .object identity

def Site.descriptor (s : Site) (id : ObjectId) : Descriptor :=
  .data (s.original id) s.writable false s.configurable

def trial := str "unlikelyValue"

theorem different (s : Site) (id : ObjectId) : s.original id ≠ trial := by
  cases s with
  | tag h =>
    cases h <;> intro h <;> cases h
  | _ => intro h; cases h

def OutcomeAt {S : Type} (s : Site) (call : Calls S) (h : Heap S) (i id : ObjectId)
    (t : Heap S) : Prop :=
  if s.configurable then
    Properties.Probed call h i s.attr (s.original id) trial s.writable t
  else
    Constants.FrozenProbe call h i s.attr (s.original id) trial ∧ t = h

def After {S : Type} (s : Site) (h : Heap S) (i : ObjectId) (t : Heap S) : Prop :=
  if s.configurable then ∃ o, t.node i = some o ∧ o.own s.attr = none
  else t = h

theorem executes {S : Type} (s : Site) (call : Calls S) {h : Heap S} {i id : ObjectId}
    {o : Object} (node : h.node i = some o) (own : o.own s.attr = some (s.descriptor id)) :
    ∃ t, OutcomeAt s call h i id t ∧ After s h i t ∧
      ∀ u, OutcomeAt s call h i id u → u = t := by
  unfold OutcomeAt After
  rw [Site.descriptor] at own
  cases attr : s.configurable with
  | false =>
    have locked : s.writable = false := by cases s <;> first | rfl | cases attr
    rw [attr,locked] at own
    exact ⟨h,⟨Constants.frozen_probe call node own (different _ _),rfl⟩,rfl,
      fun _ ok => ok.2⟩
  | true =>
    rw [attr] at own
    obtain ⟨t,run⟩ := Properties.probed call node own (different _ _)
    exact ⟨t,run,run.absent,fun _ ok => Properties.Probed.deterministic ok run⟩

structure Program where
  site : Site
  expected : Fields
  deriving Lean.ToExpr

def agrees : Site → Expected → Bool
  | .constructorLink _, .self => true
  | .tag host, .literal v => Properties.same v (.primitive (.text host.label))
  | .global,.absent | .clock,.absent | .prototype _,.absent => true
  | _,_ => false

def check (p : Program) : Bool :=
  p.site.admitted && decide (p.expected.writable = p.site.writable) &&
    !p.expected.enumerable && decide (p.expected.configurable = p.site.configurable) &&
    agrees p.site p.expected.value

def Matches (p : Program) : Prop :=
  p.site.admitted = true ∧ p.expected.writable = p.site.writable ∧
    p.expected.enumerable = false ∧ p.expected.configurable = p.site.configurable ∧
    ∀ id, (p.expected.value = .self → p.site.original id = .object id) ∧
      ∀ v, p.expected.value = .literal v → v = p.site.original id

theorem expected {s : Site} {want : Expected} (ok : agrees s want = true) (id : ObjectId) :
    (want = .self → s.original id = .object id) ∧
      ∀ v, want = .literal v → v = s.original id := by
  constructor
  · intro h
    cases h
    cases s <;> first | rfl | cases ok
  · intro v h
    cases h
    cases s with
    | tag h => exact (Properties.same_iff _ _).mp ok
    | _ => cases ok

theorem matches_check {p : Program} (ok : check p = true) : Matches p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,expected ok.2⟩

end JsProof.Test262.TemporalSurface
