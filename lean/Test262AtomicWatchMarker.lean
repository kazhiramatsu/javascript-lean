import Test262AtomicWatchLayout

/-!
A timeout precedes one more atomic load by that worker. The conditional depends only on this load. Prove serial execution over the real mark word, including the no-store branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWatch
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros Span)
open AtomicAgent (View)
open AtomicNotify (Effect Waiter Count State)
open AtomicSuspend (resume2023 notified timed)
open AtomicBatch (held called)
open AtomicRetry (Ready Weave Joint Clear fresh)
open AtomicCell (Record Serial)
open AtomicImmediate (inspected)
inductive During where
  | expired | parked | delayed
  deriving Repr, Lean.ToExpr, DecidableEq

/-- Relative order of the marker read. The gap can include a failed
    count assertion, in which case the store is never executed. -/
inductive Position where
  | prior | gap | seen
  deriving Repr, Lean.ToExpr, DecidableEq

structure Plan where
  early : List Nat
  late : List Nat
  other : During
  position : Position
  deriving Repr, Lean.ToExpr, DecidableEq

structure Valid (p : Plan) : Prop where
  schedule : AtomicBatch.Schedule .common p.early p.late
  prior : p.position = .prior → p.other = .expired
  reached : p.position = .seen → p.late = []

def Plan.stores (p : Plan) := p.late.isEmpty
def Plan.observes (p : Plan) := decide (p.position = .seen)

theorem Valid.count (ok : Valid p) : p.early.length = 3 ↔ p.late = [] :=
  ok.schedule.full_iff

theorem Valid.observed (ok : Valid p) (sees : p.observes = true) : p.stores = true := by
  rw [Plan.stores,ok.reached (of_decide_eq_true sees)]
  rfl

def stored (v : View) : Record :=
  ⟨⟨.write true (v.word 1),.discard⟩,0,⟨.write,1,1⟩⟩

theorem typed (v : View) : (stored v).Checked v.format ∧
    v.format.box (stored v).reply.result = (v.word 1).value := by
  cases v <;> exact ⟨⟨AtomicCell.transfer_iff.mp rfl,rfl⟩,rfl⟩

def probed (v : View) (visible : Bool) :=
  inspected v.layout (if visible then 1 else 0)

theorem equality (v : View) (visible : Bool) :
    v.format.box (probed v visible).reply.result = (v.word 1).value ↔ visible = true := by
  cases v <;> cases visible <;> first
    | exact iff_of_true rfl rfl
    | exact iff_of_false (by intro h; cases h) (by intro h; cases h)

def markerLog (v : View) (stores sees : Bool) : List Record :=
  if stores then
    if sees then [stored v,probed v true] else [probed v false,stored v]
  else [probed v false]

theorem marker_order (v : View) (stores sees : Bool) :
    AtomicAgent.Ordered (markerLog v stores sees) := by
  intro r present
  cases stores <;> cases sees <;> cases present <;>
    first | rfl | (rename_i h; cases h <;> first | rfl | (rename_i h; cases h))

def stateAfter (v : View) (b : Span) (h : Bytes) (store : Bool) :=
  if store then (stored v).commit b h else h

theorem marker (v : View) (b : Span) (width : b.width = v.format.width)
    (zero : b.read h = 0) (ok : Valid p) :
    Serial v.format b (markerLog v p.stores p.observes) h (stateAfter v b h p.stores) ∧
    b.read (stateAfter v b h p.stores) = (if p.stores then 1 else 0) ∧
    probed v p.observes ∈ markerLog v p.stores p.observes := by
  have write := (typed v).1
  have one := Record.observes write width zero
  cases store : p.stores with
  | false =>
    have missed : p.observes = false := by
      cases seen : p.observes with
      | true => rw [ok.observed seen] at store; cases store
      | false => rfl
    rw [missed]
    exact ⟨.cons zero ⟨.read,rfl⟩ .nil,zero,.head _⟩
  | true =>
    cases p.observes with
    | false => exact ⟨.cons zero ⟨.read,rfl⟩ (.cons zero write .nil),one,.head _⟩
    | true => exact ⟨.cons zero write (.cons one ⟨.read,rfl⟩ .nil),one,.tail _ (.head _)⟩

theorem preserved (big little : Bool)
    (mark : (span big little 3).read h = 0) (ok : Valid p) :
    let t := stateAfter (view big) (span big little 3) h p.stores
    (span big little 0).read t = (span big little 0).read h ∧
    (span big little 1).read t = (span big little 1).read h ∧
    (span big little 2).read t = (span big little 2).read h := by
  have run := (marker (view big) (span big little 3) (by cases big <;> rfl) mark ok).1
  obtain ⟨a,b,c⟩ := (apart big little).2.2.2.2
  exact ⟨run.frame a,run.frame b,run.frame c⟩

end JsProof.Test262.AtomicWatch
