import Test262TemporalCarryCall

/-!
The blocks share an intrinsic method and preserve heap effects.
Each block binds a fresh pair before calling the method. The receiver
is the first binding in both the positive and the negative direction.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCarry
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Resolution (Side)
open TemporalPrecision (Source Built Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open TemporalUnitOrder (Actors Both Install left right)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Carry (Params Config)

variable {S : Type} {r : Realm} {s : Site} {w u v t z : World S} {fn i j : ObjectId}
  {a b : Point} {strict since : Bool} {p : Params} {xs : List Literal}

structure Block where
  early : Source
  late : Source
  since : Bool
  params : Params
  expected : List Literal
  deriving Lean.ToExpr, Repr

def Block.actors (b : Block) : Actors := ⟨b.early,b.late,false⟩

def Block.address (b : Block) : Site := ⟨b.early.family,if b.since then .since else .until⟩

def Block.check (b : Block) (s : Site) :=
  match b.actors.points with
  | none => false
  | some (x,y) => decide (b.address.family = s.family ∧ b.address.op = s.op) &&
    (Carry.compute b.since b.params x.payload y.payload).any
      (fun d => TemporalHelpers.check (.duration d) .duration b.expected)

def RunBlock (strict : Bool) (r : Realm) (fn : ObjectId) (w : World S) (b : Block)
    (z : World S) :=
  ∃ a b' i j u d k, Install b.actors r w a b' i j u ∧
    Call strict r fn a b' i j b.since b.params d u k z ∧
    TemporalHelpers.Matches (.duration d) .duration b.expected

theorem execute {item : Block} (strict : Bool) (live : Live r s w) (clean : Pristine r fn w)
    (ok : item.check s = true) : ∃ z, RunBlock strict r fn w item z ∧ w.extendsHeap z := by
  unfold Block.check at ok
  cases points : item.actors.points <;> rw [points] at ok
  · cases ok
  rename_i ab
  obtain ⟨a,b⟩ := ab
  obtain ⟨same,ok⟩ := Bool.and_eq_true_iff.mp ok
  have address : item.address = s := by
    obtain ⟨fam,op⟩ := of_decide_eq_true same
    rw [← show (⟨item.address.family,item.address.op⟩ : Site) = item.address from rfl, fam, op]
  cases done : Carry.compute item.since item.params a.payload b.payload with
  | none => rw [done] at ok; cases ok
  | some d =>
    rw [done] at ok
    have good := TemporalUnitOrder.both points
    have here : Live r (site a item.since) w := by
      rw [site,good.family.1]
      change Live r item.address w
      rw [address]
      exact live
    obtain ⟨i,j,u,setup,wu⟩ := TemporalUnitOrder.install r w good
    have pair : Pair r u a b i j := setup.2.2
    obtain ⟨k,z,action,uz⟩ := call strict (here.preserved wu) (clean.more wu)
      pair good.valid.2 (Carry.computed done)
    exact ⟨_,⟨_,_,_,_,_,_,_,setup,action,TemporalHelpers.matches_check ok⟩,World.append wu uz⟩

inductive Series (strict : Bool) (r : Realm) (fn : ObjectId) :
    List Block → World S → World S → Prop where
  | done {w : World S} : Series strict r fn [] w w
  | more {w t z : World S} : RunBlock strict r fn w h t → Series strict r fn tail t z →
      Series strict r fn (h::tail) w z

theorem run {items : List Block} (strict : Bool) (live : Live r s w) (clean : Pristine r fn w)
    (ok : items.all (·.check s) = true) :
    ∃ z, Series strict r fn items w z ∧ w.extendsHeap z := by
  induction items generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons h items ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨t,action,wt⟩ := execute strict live clean ok.1
    obtain ⟨z,rest,tz⟩ := ih (live.preserved wt) (clean.more wt) ok.2
    exact ⟨_,.more action rest,World.append wt tz⟩

structure Program where
  head : Block
  tail : List Block
  deriving Lean.ToExpr,Repr

def Program.site (p : Program) := p.head.address

def check (p : Program) :=
  p.site.target.admitted && (p.head::p.tail).all (·.check p.site)

def Verified (strict : Bool) (p : Program) :=
  p.site.target.Listed ∧
    ∀ (S : Type) (r : Realm) fn (w : World S), Live r p.site w → Pristine r fn w →
      ∃ z, Series strict r fn (p.head::p.tail) w z ∧ w.extendsHeap z

theorem verified {p} (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨TemporalBuiltin.listed first,fun _ _ _ _ h c => run strict h c rest⟩

theorem realized {p strict} (h : Verified strict p) :
    ∃ r fn, ∃ w z : World Unit, Live r p.site w ∧ Pristine r fn w ∧
      Series strict r fn (p.head::p.tail) w z ∧ w.extendsHeap z := by
  obtain ⟨r,fn,w,live,clean⟩ := TemporalPrecision.witness p.site
  obtain ⟨z,body,ext⟩ := h.2 _ _ _ _ live clean
  exact ⟨_,_,_,_,live,clean,body,ext⟩

end JsProof.Test262.TemporalCarry
