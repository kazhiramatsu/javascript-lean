import Test262TemporalUnitOrderExecute

/-!
Both constructors run before the first comparison. The two binding
identities persist even when the method direction exchanges the
receiver and the operand. All loop counters stay below eleven.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalUnitOrder
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Options (Group)
open Objects.Temporal.UnitOrder
open TemporalPrecision (Source Built Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open GeneratorMeta (V key ascii)

structure Actors where
  earlier : Source
  later : Source
  since : Bool
  deriving Repr, Lean.ToExpr

def Actors.site (x : Actors) : Site :=
  ⟨x.earlier.family,if x.since then .since else .until⟩

def left (x : Actors) (early late : α) := if x.since then late else early
def right (x : Actors) (early late : α) := if x.since then early else late

structure Both (x : Actors) (a b : Point) : Prop where
  earlier : Built x.earlier a
  later : Built x.later b
  valid : a.payload.valid = true ∧ b.payload.valid = true
  family : a.payload.family = x.earlier.family ∧ b.payload.family = x.earlier.family
  offset : a.offset = 0 ∧ b.offset = 0

def Actors.points (x : Actors) : Option (Point × Point) := do
  let a ← x.earlier.point
  let b ← x.later.point
  guard (decide (x.earlier.family = x.later.family ∧ a.offset = 0 ∧ b.offset = 0))
  return (a,b)

variable {x : Actors} {a b : Point} {S : Type} {r : Realm} {w u z : World S} {i j : ObjectId}

theorem both (ok : x.points = some (a,b)) : Both x a b := by
  unfold Actors.points at ok
  obtain ⟨p,h,k⟩ := Exact.next ok
  obtain ⟨q,h',k⟩ := Exact.next k
  obtain ⟨_,test,k⟩ := Exact.next k
  obtain ⟨same,g⟩ := of_decide_eq_true (GeneratorMeta.guarded test)
  cases k
  obtain ⟨le,f,v⟩ := TemporalPrecision.built h
  obtain ⟨ri,f',v'⟩ := TemporalPrecision.built h'
  exact ⟨le,ri,⟨v,v'⟩,⟨f,f'.trans same.symm⟩,g⟩

def Install (x : Actors) (r : Realm) (w : World S) (a b : Point)
    (i j : ObjectId) (u : World S) :=
  Both x a b ∧ (∃ t, Created r w a i t ∧ Created r t b j u) ∧
    Pair r u (left x a b) (right x a b) (left x i j) (right x i j)

theorem install (r : Realm) (w : World S) (ok : Both x a b) :
    ∃ i j u, Install x r w a b i j u ∧ w.extendsHeap u := by
  obtain ⟨i,t,ca,ha,wt⟩ := TemporalRound.create r w ok.valid.1
  obtain ⟨j,u,cb,hb,tu⟩ := TemporalRound.create r t ok.valid.2
  have pair : Pair r u a b i j :=
    ⟨ha.more tu,hb,ok.family.1.trans ok.family.2.symm,ok.offset⟩
  refine ⟨i,j,u,⟨ok,⟨_,ca,cb⟩,?_⟩,World.append wt tu⟩
  cases h : x.since
  · simpa only [left,right,h,Bool.false_eq_true,ite_false] using pair
  · simpa only [left,right,h,ite_true] using pair.flip

theorem Both.direction (ok : Both x a b) :
    (left x a b).payload.family = x.earlier.family ∧
    (right x a b).payload.valid = true ∧ site (left x a b) x.since = x.site := by
  have h : (left x a b).payload.family = x.earlier.family := by
    unfold left
    split
    · exact ok.family.2
    · exact ok.family.1
  refine ⟨h,?_,?_⟩
  · unfold right
    split
    · exact ok.valid.1
    · exact ok.valid.2
  · rw [site,Actors.site,h]

structure Program where
  actors : Actors
  units : List Text
  deriving Repr, Lean.ToExpr

def check (p : Program) : Bool :=
  match p.actors.points,group p.actors.earlier.family with
  | some _,some g =>
    p.actors.site.target.admitted && decide (2 ≤ p.units.length ∧ p.units.length ≤ 10) &&
      ordered g p.units
  | _,_ => false

def Runs (strict : Bool) (p : Program) (r : Realm) (fn : ObjectId) (w z : World S) :=
  let x := p.actors
  ∃ a b i j u g, Install x r w a b i j u ∧ group x.earlier.family = some g ∧
    Loop strict r fn (left x a b) (right x a b) (left x i j) (right x i j)
      x.since g p.units (indices p.units.length) u z

def Verified (strict : Bool) (p : Program) :=
  p.actors.site.target.Listed ∧ 2 ≤ p.units.length ∧ p.units.length ≤ 10 ∧
    ∀ (S : Type) (r : Realm) fn (w : World S),
      Live r p.actors.site w → Pristine r fn w →
      ∃ z, Runs strict p r fn w z ∧ w.extendsHeap z

theorem verified {p} (ok : check p = true) (strict : Bool) : Verified strict p := by
  unfold check at ok
  cases points : p.actors.points <;> rw [points] at ok
  · cases ok
  cases scope : group p.actors.earlier.family <;> rw [scope] at ok
  · cases ok
  rename_i ab g
  obtain ⟨a,b⟩ := ab
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨TemporalBuiltin.listed ok.1.1,ok.1.2.1,ok.1.2.2,?_⟩
  intro S r fn w live clean
  have good := both points
  obtain ⟨i,j,u,setup,wu⟩ := install r w good
  obtain ⟨family,valid,eq⟩ := good.direction
  have scope' := family.symm ▸ scope
  have here : Live r (site (left p.actors a b) p.actors.since) u :=
    eq.symm ▸ (live.preserved wu)
  obtain ⟨z,body,uz⟩ := loop strict here (clean.more wu) setup.2.2 valid scope'
    (fun _ mem => each ok.2 mem)
  exact ⟨_,⟨_,_,_,_,_,_,setup,scope,body⟩,World.append wu uz⟩

theorem realized {p strict} (h : Verified strict p) :
    ∃ r fn, ∃ w z : World Unit, Live r p.actors.site w ∧ Pristine r fn w ∧
      Runs strict p r fn w z ∧ w.extendsHeap z := by
  obtain ⟨r,fn,w,live,clean⟩ := TemporalPrecision.witness p.actors.site
  obtain ⟨z,run,ext⟩ := h.2.2.2 _ _ _ w live clean
  exact ⟨_,_,_,_,live,clean,run,ext⟩

end JsProof.Test262.TemporalUnitOrder
