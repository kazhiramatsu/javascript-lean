import Test262IntlDurationTemporalAccess
import Test262TemporalDurationOperandSyntax
import ObjectIntlDurationInput

/-!
Temporal proposal §§7.5.12 and 15.10. Both calls make fresh Temporal durations using the same held internal slots. The replacement of every public accessor is visible to an ordinary Get, which would now throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTemporal
open Values Objects


open Objects.Temporal (World)
open Intl.Duration (Axis Record)
open Intl.Duration.Render.Helper (table)
open TemporalInvalid (Realm)
open TemporalDurationString (Make Stored make_duration)
open TemporalDurationOperand (Copy copied)

variable {w t : World Unit} {r : Realm} {i : ObjectId} {d : Record}

def change (w : World Unit) (a : ObjectId) (o : Object) :=
  {w with heap:=w.heap.setNode a o}

theorem retained (held : Stored r w i (.duration d)) (other : i ≠ a) (o : Object) :
    Stored r (change w a o) i (.duration d) := by
  refine ⟨held.valid,held.slot,?_⟩
  rw [change,Heap.node_setNode_other _ other]
  exact held.node

theorem ownMissing (held : Stored r w i (.duration d))
    (tampered : w.heap.node (r.prototype .duration) = some poisoned)
    (k : Axis) (call : Calls Unit) :
    Get call w.heap i (key k) (.object i) 2 (call (tag k+11) (.object i) [] w.heap) :=
  ⟨_,.parent held.node rfl rfl (.own tampered (replaced k)),.getter⟩

def raises (error : Objects.Value) : Calls Unit :=
  fun _ _ _ heap => (.throwValue error,heap)

def Interleaved (r : Realm) (w : World Unit) (d : Record) :=
  ∃ i u j v l z, Make r w (.duration d) i u ∧
    Copy r u d i j v ∧ v.heap.node (r.prototype .duration) = some prototype ∧
    RewriteAll prototype table poisoned ∧
    let after := change v (r.prototype .duration) poisoned
    Copy r after d i l z ∧ j ≠ l ∧
    (∀ k error, Get (raises error) after.heap i (key k) (.object i) 2
      (.throwValue error,after.heap))

theorem interleaved (valid : d.valid = true)
    (initial : w.heap.node (r.prototype .duration) = some prototype) : Interleaved r w d := by
  obtain ⟨i,u,first,held,growth⟩ := make_duration r w valid
  obtain ⟨j,v,one⟩ := copied held
  have originalNode := ((World.append growth one.growth).2 _ _ initial).1
  have different : i ≠ r.prototype .duration := by
    intro eq
    have miss := first.created.2.1
    rw [eq,initial] at miss
    cases miss
  have kept := retained one.unchanged different poisoned
  obtain ⟨l,z,two⟩ := copied kept
  have through := Heap.node_setNode originalNode poisoned
  refine ⟨i,u,j,v,l,z,first,one,originalNode,rewrites.2,two,?_,fun k err =>
    ownMissing kept through k (raises err)⟩
  have notProto : j ≠ r.prototype .duration := by
    intro eq
    have miss := one.conversion
    cases miss with
    | string bad _ _ => cases bad
    | copy _ _ made =>
      have no := made.created.2.1
      rw [eq,(growth.2 _ _ initial).1] at no
      cases no
  have previous := retained one.result notProto poisoned
  intro same
  have yes := previous.node
  rw [same] at yes
  cases two.conversion with
  | string bad _ _ => cases bad
  | copy _ _ made =>
    have no := made.created.2.1
    rw [yes] at no
    cases no

def realm : Realm :=
  ⟨⟨21,22,23,24,fun _ => 0,25,fun n => decide (0 < n ∧ n ≤ 20) || n == 24 || n == 25⟩,26,27⟩

-- Distinct accessor identities occupy 1..10 and 11..20 in this projection.
def initial : World Unit :=
  ⟨⟨prototype :: List.replicate 27 {},()⟩,fun _ => none,0⟩

theorem changes (valid : d.valid = true) : Interleaved realm initial d :=
  interleaved valid rfl

theorem previousEdition (xs : Text) (h : Intl.Duration.Store) :
    Intl.Duration.Analyzed h (.scalar (.primitive (.text xs))) ⟨[],.error .textInput⟩ ∧
    ∀ f, Intl.Duration.resolve f (.scalar (.primitive (.text xs))) = some .rangeError := by
  exact ⟨.string,fun _ => rfl⟩

end JsProof.Test262.IntlDurationTemporal
