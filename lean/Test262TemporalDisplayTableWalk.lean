import Test262TemporalDisplayTableCalls

/-!
Each test pair is read using its own array descriptors. Get the
outer length and index again on every iteration, and read the length
at the final iterator step. All reads are on the current heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayTable
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalInvalid (Realm Site Live text)
open TemporalPrecision (Entries Bag Pristine)
open TemporalStringPrecision (Saved Bound site)
open TemporalFractionalDigits (Address Known Names Query Observed)
open TemporalTypes (Available)
open TemporalLex (Reader take word string endTest)
open TemporalFractionalDigits (addName initial Created)

def Unpacked (w : World S) (c : Cell) :=
  let xs := c.row.values c.receiver
  Reads w.heap c.entry lengthKey (.primitive (.number (.ofNat xs.length))) ∧
    (∀ k v, Arrays.slot (xs.map some) k = some v → Reads w.heap c.entry (indexKey k) v)

inductive Walk (strict : Bool) (r : Realm) (fn : ObjectId) (m : Mode) (name : String)
    (a n : Nat) : World S → Nat → List Cell → World S → Prop where
  | done {w : World S} : Reads w.heap a lengthKey (.primitive (.number (.ofNat n))) →
      Walk strict r fn m name a n w n [] w
  | more {w u t : World S} {k cs} {c : Cell} :
      Reads w.heap a lengthKey (.primitive (.number (.ofNat n))) → k < n →
      Reads w.heap a (indexKey k) c.ref → Unpacked w c → NamesBound strict name c →
      calls m c.row = some c.body → Steps strict r fn c.payload c.receiver w c.body u →
      Walk strict r fn m name a n u (k+1) cs t →
      Walk strict r fn m name a n w k (c::cs) t

variable {S : Type} {r : Realm} {w u t : World S} {f : Family} {strict : Bool}
  {fn i j a : ObjectId} {d : Address} {ns out : Names} {v : Payload} {x : Row} {m : Mode}

theorem unpacked {c : Cell} (ready : Ready r f m w c) : Unpacked w c := by
  obtain ⟨len,read⟩ := ready.2.2.1.2 _ (World.unchanged _)
  refine ⟨len,?_⟩
  intro k value hit
  have yes := read k value hit
  rw [Nat.zero_add] at yes
  exact yes

theorem walk {cs : List Cell} {n k} (strict : Bool) (name : String) (live : Live r (site f) w)
    (clean : Pristine r fn w) (slots : Available w a n k (cs.map Cell.ref))
    (hold : ∀ c ∈ cs, Ready r f m w c) :
    ∃ t, Walk strict r fn m name a n w k cs t ∧ w.extendsHeap t := by
  induction cs generalizing k w with
  | nil =>
    have done : k = n := slots.1
    rw [done]
    exact ⟨_,.done (slots.2 _ (World.unchanged _)).1,World.unchanged _⟩
  | cons c cs ih =>
    have ready := hold c (.head _)
    obtain ⟨len,get⟩ := slots.2 _ (World.unchanged _)
    obtain ⟨u,step,grow⟩ := steps (strict := strict) (by rw [ready.1]; exact live)
      clean ready.2.1 (writes ready.2.2.2.1) ready.2.2.2.2
    obtain ⟨t,tail,more⟩ := ih (live.preserved grow) (clean.more grow)
      (slots.next grow) (fun x hit => (hold x (.tail _ hit)).keep grow)
    have lt : k < n := by
      have h : k + ((cs.map Cell.ref).length+1) = n := slots.1
      rw [← h,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    exact ⟨_,.more len lt (get 0 c.ref rfl) (unpacked ready) (names _ _ _)
      ready.2.2.2.1 step tail,World.append grow more⟩

end JsProof.Test262.TemporalDisplayTable
