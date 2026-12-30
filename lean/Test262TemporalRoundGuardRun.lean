import Test262TemporalRoundGuardExecute

/-!
Keep one receiver through successive calls and caught exceptions.
For the forEach variant, bind the same array whose indexed elements
supply the smallest units, with a separate options bag per callback.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundGuard
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready)
open TemporalTypes (Global TypeErrorInfo Fault)
open TemporalPrecision (Bag Pristine Seen)
open TemporalRound (Point Held Created)
open Objects.Temporal.RoundGuard (Fields Settings Decision Problem Edge)
open Objects.Temporal.Options (Measure Field)
open TemporalTransfer (Bound bound)
variable {S : Type} {r : Realm} {e : TypeErrorInfo} {f : Family}
  {w t u z : World S} {p : Point} {i j fn : ObjectId} {strict : Bool}
  {a : Source} {b : Bag} {q : Query} {o : Fields} {s : Settings}

open TemporalInfinity (Sequence Series element)
open TemporalInvalid (text)
open IntrinsicOwn (Reads)

def Visit (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (p : Point) (i : ObjectId) (n : Number) (x : Text) (w t : World S) :=
  Call strict r e fn p i (indexed n x) w t

def Run (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (p : Point) (i : ObjectId) (b : Body) (w t : World S) :=
  match b with
  | .list qs => !qs.isEmpty = true ∧ Sequence (Call strict r e fn p i) qs w t
  | .each xs n => 0 < xs.length ∧ ∃ a u,
      TemporalTypes.Literal r w (xs.map text) a u ∧ Bound strict "units" (.object a) ∧
      Reads u.heap a Assign.lengthKey (.primitive (.number (.ofNat xs.length))) ∧
      Series (Visit strict r e fn p i n) (element text a xs.length) u 0 xs t

theorem run {b : Body} (strict : Bool) (h : Home r e fn p.payload.family w)
    (base : Held r w p i) (ok : b.valid p = true) :
    ∃ t, Run strict r e fn p i b w t ∧ w.extendsHeap t := by
  cases b with
  | list qs =>
    rw [Body.valid,Bool.and_eq_true] at ok
    obtain ⟨t,seq,ext⟩ := TemporalInfinity.sequenceAt (step := Call strict r e fn p i)
      (fun q mem _ ext => call strict (h.keep ext) (base.more ext)
        (TemporalZone.each_valid ok.2 mem)) 0
    exact ⟨_,⟨ok.1,seq⟩,ext⟩
  | each xs n =>
    rw [Body.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨t,loop,ext⟩ := TemporalInfinity.loop (step := Visit strict r e fn p i n) r true text
      (fun x mem _ ext => by
        have fact := TemporalZone.each_valid ok.2 mem
        exact call strict (h.keep ext) (base.more ext) (q := indexed n x) fact) ok.1.2
    change TemporalInfinity.ForEach _ _ _ _ _ _ at loop
    obtain ⟨a,u,created,length,steps⟩ := loop
    exact ⟨t,⟨ok.1.1,a,u,created,bound strict _ _,length,steps⟩,ext⟩

variable {g : Program}

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (g : Program) (w t : World S) :=
  ∃ p i u, Selected strict r w g.source p ∧ p.payload.family = g.source.family ∧
    Created r w p i u ∧ Bound strict g.receiver (.object i) ∧
    Run strict r e fn p i g.body u t ∧ Held r t p i ∧ w.extendsHeap t

def Verified (strict : Bool) (g : Program) :=
  g.site.target.Listed ∧ RoundGuard.supported g.source.family = true ∧
    ∀ {S : Type} {r : Realm} {e : TypeErrorInfo} {fn : ObjectId} {w : World S},
      Home r e fn g.source.family w → ∃ t, Executed strict r e fn g w t

theorem verified (ok : check g = true) (strict : Bool) : Verified strict g := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨p,receiver,commands⟩ := TemporalTransfer.some_hit ok.2
  refine ⟨TemporalBuiltin.listed ok.1.1,ok.1.2,?_⟩
  intro S r e fn w h
  obtain ⟨source,same,valid⟩ := select strict h receiver
  obtain ⟨i,u,created,base,wu⟩ := TemporalRound.create r w (p := p) valid
  have start : Home r e fn p.payload.family u := by rw [same]; exact h.keep wu
  obtain ⟨t,ran,ut⟩ := run strict start base commands
  exact ⟨t,p,i,u,source,same,created,bound strict _ _,ran,base.more ut,World.append wu ut⟩

theorem realized (v : Verified strict g) :
    ∃ t, Executed strict Initial.realm ⟨8,9⟩ 11 g (Initial.world g.source.family) t :=
  v.2.2 (Initial.possible _)

end JsProof.Test262.TemporalRoundGuard
