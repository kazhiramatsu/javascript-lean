import Test262TemporalStringSeriesLoop

/-!
The ordinary rows and optional loop share one set of anchor identities.
Every accepted program has an execution in the concrete initial realm,
as well as in any other realm satisfying the same field premises.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Kind)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.StringSeries (Point family equal difference Parsed)
open ZoneString (Zone label)
variable {S : Type} {s : Signature} {z : Bool} {r : Realm}
  {p : Program} {a : Anchor} {q : Probe} {as : List Anchor} {x : Text} {b c : Point}
  {i j k : ObjectId} {strict : Bool} {host : Host}
open TemporalZone (Zones store)
open TemporalRound (Held Created)
open TemporalInvalid (Ready Caught)
open TemporalTransfer (Bound bound)
variable {m n l : Memory S}
variable {ids : Names}
open TemporalInvalid (text)
open TemporalPrecision (Bag Seen)
open Objects.Temporal.Options (Field)

def Swept (strict : Bool) (host : Host) (s : Signature) (as : List Anchor)
    (ids : Names) (m n : Memory S) : Option Sweep → Prop
  | none => m = n
  | some plan => Repeated strict host s as ids plan m n

theorem swept {plan : Option Sweep} (strict : Bool) (h : Home host s m.state)
    (env : Present host.realm s.zoned as ids m) (ok : plan.all (Sweep.valid s as) = true) :
    ∃ n, Swept strict host s as ids m n plan ∧ Ext m n := by
  cases plan with
  | none => exact ⟨m,rfl,Ext.refl _⟩
  | some g => exact repeated strict h env (g := g) ok

structure Executed (strict : Bool) (host : Host) (p : Program) (m n : Memory S) : Prop where
  distinct : p.declarations.Nodup
  listed : p.sig.site.target.Listed
  source : Sources strict p.rows
  steps : ∃ ids u v, Setup strict host.realm p.sig p.anchors m ids u ∧
    Rows strict host p.sig p.anchors ids p.rows u v ∧
    Swept strict host p.sig p.anchors ids v n p.loop ∧
    Present host.realm p.sig.zoned p.anchors ids n
  frame : Ext m n

def check (helpers : Bool) (p : Program) :=
  decide (p.helpers = helpers ∧ p.declarations.Nodup ∧ (p.rows ≠ [] ∨ p.loop.isSome = true)) &&
    p.anchors.all (Anchor.valid p.sig.zoned) &&
    p.rows.all (Row.valid p.sig p.anchors) && p.loop.all (Sweep.valid p.sig p.anchors)

def Verified (helpers strict : Bool) (p : Program) :=
  p.helpers = helpers ∧ (p.rows ≠ [] ∨ p.loop.isSome = true) ∧
    ∀ (S : Type) (host : Host) (m : Memory S), Home host p.sig m.state →
      ∃ n, Executed strict host p m n

theorem verified {helpers} (ok : check helpers p = true) (strict : Bool) :
    Verified helpers strict p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨same,unique,nonempty⟩,init⟩,single⟩,many⟩ := ok
  refine ⟨same,nonempty,?_⟩
  intro S host m h
  obtain ⟨ids,u,establish,env,mu⟩ := setup strict h init
  obtain ⟨v,first,uv⟩ := rows strict (h.more mu.heap) env single
  obtain ⟨n,second,vn⟩ := swept strict (h.more (mu.next uv).heap) (env.more uv) many
  exact ⟨n,unique,listed _,sources _ _,⟨ids,u,v,establish,first,second,env.more (uv.next vn)⟩,
    mu.next (uv.next vn)⟩

def empty (s : Signature) : Memory Unit := ⟨Initial.world s,fun _ => none⟩

theorem realized {helpers} (proof : Verified helpers strict p) :
    ∃ n, Executed strict Initial.host p (empty p.sig) n :=
  proof.2.2 Unit Initial.host (empty p.sig) (Initial.live _)

end JsProof.Test262.TemporalStringSeries
