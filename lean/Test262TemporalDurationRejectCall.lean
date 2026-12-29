import Test262TemporalDurationRejectMerge

/-!
Read the receiver once at construction and carry the payload through
later allocations. Requiring the same internal slot rules out an
unrelated brand error or a different set of defaults.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalDurationReject
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)

structure Call where
  site : Site
  input : TemporalConstruct.Input
  deriving Lean.ToExpr

def Call.updates (c : Call) := decide (c.site.op = .withFields)

def Call.accepts (c : Call) : Bool :=
  match c.site.op with
  | .add | .subtract => decide (c.site.family ≠ .monthDay)
  | .withFields => decide (c.site.family = .duration)
  | _ => false

def Call.defaults (c : Call) : Duration :=
  match c.updates,c.input.evaluate with
  | true, some (.duration d) => d
  | _,_ => {}

structure Admitted (c : Call) : Prop where
  listed : c.site.target.Listed
  method : c.site.op.proto = true
  accepts : c.accepts = true
  valid : TemporalInvalid.appropriate c.site.family c.input = true

def Call.ok (c : Call) :=
  c.site.target.admitted && c.site.op.proto && c.accepts &&
    TemporalInvalid.appropriate c.site.family c.input

theorem admitted {c : Call} (ok : c.ok = true) : Admitted c := by
  rw [Call.ok,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨TemporalBuiltin.listed ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

structure Context (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (c : Call) (i : ObjectId)
    (w : World S) : Prop where
  legal : Admitted c
  global : Global r e c.site w
  clean : Pristine r fn w
  ready : Ready r w c.site.family i
  same : w.internal i = c.input.evaluate

variable {S : Type} {r : Realm} {w t : World S} {s : Site} {e : TypeErrorInfo} {fn i j : ObjectId} {a : Shape} {ks : List Part} {xs : Fields} {d : Duration} {f : Fault} {c : Call}

theorem Context.preserved (h : Context r e fn c i w) (ext : w.extendsHeap t) :
    Context r e fn c i t := by
  obtain ⟨_,_,_,_,node⟩ := h.ready
  exact ⟨h.legal,h.global.preserved ext,h.clean.preserved ext,h.ready.preserved ext,
    (ext.2 _ _ node).2.trans h.same⟩

theorem Context.receiver (h : Context r e fn c i w) (update : c.updates = true) :
    w.internal i = some (.duration c.defaults) := by
  obtain ⟨v,slot,family,_⟩ := h.ready
  have current := h.same.symm.trans slot
  have op := of_decide_eq_true update
  have fam := h.legal.accepts
  rw [Call.accepts,op] at fam
  have same : v.family = .duration := family.trans (of_decide_eq_true fam)
  rw [Call.defaults,update,current,slot]
  cases v <;> first | rfl | cases same

theorem Call.zero (no : c.updates = false) :
    c.defaults = {} := by
  rw [Call.defaults,no]

theorem setup (legal : Admitted c) (g : Global r e c.site w) (clean : Pristine r fn w) :
    ∃ i u, TemporalInvalid.New r w c.input i u ∧ Context r e fn c i u ∧ w.extendsHeap u := by
  obtain ⟨i,u,made,ready,ext⟩ := TemporalInvalid.new_value r w legal.valid
  refine ⟨_,_,made,⟨legal,g.preserved ext,clean.preserved ext,ready,?_⟩,ext⟩
  obtain ⟨v,run,_,_,state⟩ := made
  exact state.2.2.2.1.trans run.symm

end JsProof.Test262.TemporalDurationReject
