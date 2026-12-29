import Test262TemporalFractionValue

/-!
Share the same receiver and ordered duration reads across calls. A
static Duration.from has no receiver to brand. A prototype call must
first establish that the previously constructed receiver has exactly
the slots for the selected method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalFraction
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean)

structure Program where
  site : Site
  binding : Option Fixture
  keys : List Part
  signs : List Bool
  deriving Lean.ToExpr

def supports (s : Site) :=
  match s.op with
  | .add | .subtract => decide (s.family ≠ Family.monthDay)
  | .withFields | .fromString => decide (s.family = Family.duration)
  | _ => false

def bound (p : Program) :=
  if p.site.op.proto then TemporalInvalid.initialized p.site.family p.binding
  else p.binding.isNone

def check (p : Program) :=
  p.site.target.admitted && supports p.site && TemporalInvalid.prepared p.site p.binding &&
    bound p && TemporalDurationReject.bounded p.keys && !p.signs.isEmpty &&
    p.keys.all (fun k => TemporalInfinity.reaches [] k durationKeys)

structure Checked (p : Program) : Prop where
  listed : p.site.target.Listed
  method : supports p.site = true
  prepared : TemporalInvalid.prepared p.site p.binding = true
  receiver : bound p = true
  size : TemporalDurationReject.bounded p.keys = true
  tests : p.signs.isEmpty = false
  all : ∀ k, k ∈ p.keys → TemporalInfinity.reaches [] k durationKeys = true

variable {S : Type} {w t u : World S} {r : Realm} {s : Site} {p : Program}
  {i j : ObjectId} {k : Part} {v : V} {neg : Bool} {strict : Bool}

theorem checked (h : check p = true) : Checked p := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨listed,kind⟩,init⟩,ready⟩,size⟩,tests⟩,all⟩ := h
  exact ⟨TemporalBuiltin.listed listed,kind,init,ready,size,tests,(Values.checked_all _ _).mp all⟩

structure Context (r : Realm) (p : Program) (i : ObjectId) (w : World S) : Prop where
  live : Live r p.site w
  clean : Clean r w
  shared : TemporalInvalid.Shared r w p.site p.binding i
  ready : p.site.op.proto = true → Ready r w p.site.family i

theorem Context.preserved (h : Context r p i w) (e : w.extendsHeap t) :
    Context r p i t :=
  ⟨h.live.preserved e,h.clean.preserved e,h.shared.preserved e,fun yes => (h.ready yes).preserved e⟩

theorem setup (live : Live r p.site w) (clean : Clean r w) (h : Checked p) :
    ∃ i u, TemporalInvalid.Setup r w p.binding i u ∧ Context r p i u ∧ w.extendsHeap u := by
  obtain ⟨i,u,init,shared,e⟩ := TemporalInvalid.setup r w h.prepared
  refine ⟨i,u,init,⟨live.preserved e,clean.preserved e,shared,?_⟩,e⟩
  intro yes
  have ok := h.receiver
  rw [bound,yes] at ok
  exact shared ok

end JsProof.Test262.TemporalFraction
