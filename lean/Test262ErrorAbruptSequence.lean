import Test262ErrorAbruptGetter

/-!
The assert.throws witness is either a builtin TypeError completion or an allocated object whose constructor resolves to the harness function. Every callback starts in the state left by the preceding one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorAbrupt
open JsProof.Values JsProof.Objects
open Objects.ErrorText (nameKey messageKey defaultName)
open Objects.Conversion (toStringKey valueOfKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (ops text)
open ErrorFamily (Family)

inductive Request where
  | convert (site : Site) (bad : Bad)
  | getter (field : Field)
  deriving Repr, Lean.ToExpr

def Request.run (h : Store) : Request → Option (Outcome Unit V)
  | .convert s b =>
    let (v,t) := b.argument h
    s.run t v
  | .getter field => field.show h

def Request.leaves (h : Store) : Request → Store
  | .convert s b =>
    let (v,t) := b.argument h
    (t.allocate (s.receiver v)).2
  | .getter field =>
    ((field.receiver h).2.allocate (testError [])).2

def Request.harness : Request → Bool
  | .convert .. => false
  | .getter _ => true

inductive Caught (h : Store) (req : Request) (t : Store) : Bool → Prop where
  | builtin : req.run h = some (.typeError,t) → Caught h req t false
  | test262 : req.run h = some (.throwValue (.object i),t) →
      h.node i = none → t.node i = some (testError []) →
      Get quiet t i (varKey "constructor") (.object i) t.nodes.length (.normal (.object testCtor),t) →
      Caught h req t true

theorem Request.caught {h : Store} (ok : Prepared h) (req : Request) :
    Caught h req (req.leaves h) req.harness ∧ Prepared (req.leaves h) := by
  cases req with
  | convert s b =>
    refine ⟨.builtin ?_,?_⟩
    · have step := (failAt ok.toRealm s b).1
      exact step
    · cases b with
      | symbol => exact ok.more _
      | blocked r => exact (ok.more (blocked r)).more _
  | getter f =>
    obtain ⟨step,valid,_,node,read⟩ := f.throws ok
    refine ⟨.test262 step ?_ node read,valid⟩
    let obj := f.ownObject h.nodes.length
    have fresh : (f.receiver h).2.node (f.receiver h).2.nodes.length = none :=
      (f.receiver h).2.allocate_fresh (testError [])
    cases earlier : h.node (f.receiver h).2.nodes.length with
    | none => rfl
    | some old =>
      have kept := Heap.allocate_preserves (Heap.allocate_preserves earlier {}) obj
      cases fresh.symm.trans kept

theorem Caught.unique {h t u : Store} (a : Caught h req t x) (b : Caught h req u y) :
    x = y ∧ t = u := by
  cases a with
  | builtin p | test262 p =>
    cases b with
    | builtin q | test262 q =>
      cases Option.some.inj (p.symm.trans q) <;> exact ⟨rfl,rfl⟩

structure Check where
  harness : Bool
  call : Request
  deriving Repr, Lean.ToExpr

def agrees (c : Check) := decide (c.harness = c.call.harness)

inductive Sequence : Store → List Check → Store → Prop where
  | nil : Sequence h [] h
  | step : Caught h c.call u c.harness → Sequence u cs t → Sequence h (c::cs) t

theorem sequence_iff {h : Store} (ok : Prepared h) :
    ∀ cs : List Check, cs.all agrees = true ↔ ∃ t, Sequence h cs t := by
  intro cs
  induction cs generalizing h with
  | nil => exact ⟨fun _ => ⟨_,.nil⟩,fun _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨caught,ready⟩ := c.call.caught ok
    rw [List.all_cons,Bool.and_eq_true,agrees,decide_eq_true_eq]
    constructor
    · intro ⟨kind,rest⟩
      obtain ⟨t,next⟩ := (ih ready).mp rest
      exact ⟨t,.step (kind.symm ▸ caught) next⟩
    · intro ⟨t,steps⟩
      cases steps with
      | step first rest =>
        obtain ⟨kind,rfl⟩ := first.unique caught
        exact ⟨kind,(ih ready).mpr ⟨t,rest⟩⟩

end JsProof.Test262.ErrorAbrupt
