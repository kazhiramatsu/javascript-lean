import Test262TemporalStringSeriesRows

/-!
Dense literal traversal with an initial length for forEach and a live
length at every for-of step including the terminal read. Each value
comes from its own index on the accumulated heap.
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
open IntrinsicOwn (Reads)
open Assign (lengthKey indexKey)
variable {g : Sweep} {aId len pos : Nat} {xs : List Text}

def Sweep.valid (s : Signature) (as : List Anchor) (g : Sweep) :=
  decide (g.values ≠ [] ∧ g.values.length ≤ Arrays.maxLength) &&
  !g.probes.isEmpty && g.probes.all (·.bind.isNone) &&
  g.values.all (fun x => g.probes.all (permitted s as x))

def Parameter (strict forOf : Bool) (x : Text) : Prop :=
  if forOf then Bound strict "str" (text x) else Variable strict x []

theorem parameter (strict forOf : Bool) (x : Text) : Parameter strict forOf x := by
  cases forOf
  · exact mutable_string _ _ _
  · exact bound _ _ _

def Length (w : World S) (a len : Nat) :=
  Reads w.heap a lengthKey (.primitive (.number (.ofNat len)))

inductive Visit (strict : Bool) (host : Host) (s : Signature) (as : List Anchor)
    (ids : Names) (g : Sweep) (a len : Nat) :
    Memory S → Nat → List Text → Memory S → Prop
  | done {w : Memory S} : (g.forOf = true → Length w.state a len) →
      Visit strict host s as ids g a len w len [] w
  | step {w u t : Memory S} {index : Nat} {x : Text} {xs : List Text} :
      (g.forOf = true → Length w.state a len) → index < len →
      Reads w.state.heap a (indexKey index) (text x) → Parameter strict g.forOf x →
      Probed strict host s as ids x g.probes w u →
      Visit strict host s as ids g a len u (index + 1) xs t →
      Visit strict host s as ids g a len w index (x::xs) t

theorem visit (strict : Bool) (h : Home host s m.state)
    (env : Present host.realm s.zoned as ids m)
    (items : TemporalTypes.Available m.state aId len pos (xs.map text))
    (ok : xs.all (fun x => g.probes.all (permitted s as x)) = true) :
    ∃ n, Visit strict host s as ids g aId len m pos xs n ∧ Ext m n := by
  induction xs generalizing m pos with
  | nil =>
    have done : pos = len := items.1
    rw [done]
    exact ⟨m,.done (fun _ => (items.2 _ (World.unchanged _)).1),Ext.refl _⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.map_cons] at items
    obtain ⟨size,index⟩ := items.2 _ (World.unchanged _)
    have lt : pos < len := by
      have eq : pos + ((xs.map text).length + 1) = len := items.1
      rw [← eq,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    obtain ⟨u,head,mu⟩ := probes strict h env ok.1
    obtain ⟨t,tail,ut⟩ := ih (h.more mu.heap) (env.more mu) (items.next mu.heap) ok.2
    exact ⟨t,.step (fun _ => size) lt (index 0 (text x) rfl) (parameter _ _ _) head tail,mu.next ut⟩

def Repeated (strict : Bool) (host : Host) (s : Signature) (as : List Anchor) (ids : Names)
    (g : Sweep) (m n : Memory S) :=
  ∃ a u, TemporalTypes.Literal host.realm m.state (g.values.map text) a u ∧
    (g.forOf = false → Length u a g.values.length) ∧
    Visit strict host s as ids g a g.values.length ⟨u,m.zones⟩ 0 g.values n

theorem repeated (strict : Bool) (h : Home host s m.state)
    (env : Present host.realm s.zoned as ids m) (ok : g.valid s as = true) :
    ∃ n, Repeated strict host s as ids g m n ∧ Ext m n := by
  simp only [Sweep.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have small : (g.values.map text).length ≤ Arrays.maxLength := by
    rw [List.length_map]
    exact ok.1.1.1.2
  obtain ⟨a,u,created,items,made⟩ := TemporalTypes.literal host.realm m.state small
  rw [List.length_map] at items
  have mu := Ext.plain m made
  obtain ⟨n,walked,un⟩ := visit strict (h.more made) (env.more mu) items ok.2
  exact ⟨n,⟨a,u,created,fun _ => (items.2 _ (World.unchanged _)).1,walked⟩,mu.next un⟩

end JsProof.Test262.TemporalStringSeries
