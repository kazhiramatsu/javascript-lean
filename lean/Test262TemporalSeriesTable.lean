import Test262TemporalSeriesBody
import Test262TemporalRoundTable

/-!
Allocate all inner arrays before processing any row. A read projects
the two destructured values from the same array. The for-of path stores
the original string directly in the outer array. Later fresh allocations
preserve the lengths and all previous entries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalSeries
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (V key str)
open TopLevel (Env)
open TemporalMerge (Params Calendars Live At Ready put)
open TemporalDay (Statement State Dates Trial Step Host Extension same)

open TemporalTypes (Literal Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)

def write (r : Host) (m : Mode) (x : Row) (w : World S) (item : V) (t : World S) :=
  match m with
  | .each => ∃ a, Literal r.base w [x.number,x.text] a t ∧ item = Objects.Value.object a
  | .codes .. => item = x.text ∧ w = t

def project (m : Mode) (w : World S) (x : Row) (item : V) :=
  match m with
  | .each =>
    ∃ a, item = Objects.Value.object a ∧ Reads w.heap a lengthKey (.primitive (.number (.ofNat 2))) ∧
      Reads w.heap a (indexKey 0) x.number ∧ Reads w.heap a (indexKey 1) x.text
  | .codes .. => item = x.text

theorem prepare (r : Host) (m : Mode) (xs : List Row) :
    TemporalRound.Prepare (S := S) (write r m) (project m) xs := by
  intro x _ w
  cases m with
  | codes => exact ⟨x.text,w,⟨rfl,rfl⟩,World.unchanged _,fun _ _ => rfl⟩
  | each =>
    have small : [x.number,x.text].length ≤ Arrays.maxLength := by change 2 ≤ _; decide
    obtain ⟨a,v,made,items,keep⟩ := TemporalTypes.literal r.base w small
    refine ⟨Objects.Value.object a,v,⟨a,made,rfl⟩,keep,?_⟩
    intro t later
    obtain ⟨len,read⟩ := items.2 _ later
    exact ⟨a,rfl,len,read 0 _ rfl,read 1 _ rfl⟩

/-- In forEach the bound comes from the initial length. For the default
array iterator each read uses the live length. Both agree here. -/
def lengthAt (w : World S) (a n : Nat) := Reads w.heap a lengthKey (.primitive (.number (.ofNat n)))

inductive Visit (strict : Bool) (r : Host) (p : Params) (l : Loop) (opt : ObjectId)
    (e : Env) (a n : Nat) :
    Nat → List (Row × V) → World S → Calendars → World S → Calendars → Prop where
  | done (last : lengthAt w a n) : Visit strict r p l opt e a n n [] w store w store
  | more {j x val xs w store u next t later}
      (length : lengthAt w a n) (lt : j < n) (read : Reads w.heap a (indexKey j) val)
      (bind : project l.mode w x val)
      (first : Body strict r p l x opt e w store u next)
      (tail : Visit strict r p l opt e a n (j+1) xs u next t later) :
      Visit strict r p l opt e a n j ((x,val)::xs) w store t later

variable {S : Type} {p : Params} {w : World S} {r : Host} {e : Env} {d : Dates}
  {store : Calendars} {opt : ObjectId} {l : Loop} {a n j : Nat} {xs : List (Row × V)}

theorem visit (strict : Bool) (ready : State r p opt d e w store)
    (items : Available w a n j (xs.map Prod.snd))
    (ok : ∀ b ∈ xs, l.good p d b.1 = true)
    (views : ∀ b ∈ xs, ∀ t, w.extendsHeap t → project l.mode t b.1 b.2) :
    ∃ t later, Visit strict r p l opt e a n j xs w store t later ∧ Extension w store t later := by
  induction xs generalizing j w store with
  | nil =>
    have stop : j = n := items.1
    subst j
    exact ⟨w,store,.done (items.2 _ (World.unchanged _)).1,same (World.unchanged _) _⟩
  | cons b xs ih =>
    rw [List.map_cons] at items
    have lt : j < n := by
      have eq : j + ((xs.map Prod.snd).length + 1) = n := items.1
      rw [← eq,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    obtain ⟨len,access⟩ := items.2 _ (World.unchanged _)
    obtain ⟨u,next,first,kept⟩ := body strict ready (ok b (.head _))
    obtain ⟨t,later,tail,last⟩ := ih (ready.extend kept) (items.next kept.kept)
      (fun b h => ok b (.tail _ h))
      (fun b h _ ex => views b (.tail _ h) _ (World.append kept.kept ex))
    exact ⟨t,later,.more len lt (access 0 _ rfl) (views b (.head _) _ (World.unchanged _))
      first tail,kept.trans last⟩

end JsProof.Test262.TemporalSeries
