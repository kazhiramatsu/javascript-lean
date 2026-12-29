import Test262TemporalRowsTable

/-!
forEach takes the initial length. The array iterator reads the current
length on each step. The arrays retain their lengths and every stored
entry across all the allocations and exceptions in an iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRows
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars OptionAt)
open TemporalBoundary (Host Live Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State seek storedDuration Scope)
open TemporalSeries (Row)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

open IntrinsicOwn (Reads)
open Assign (indexKey)
open TemporalSeries (lengthAt)
open TemporalTypes (Available)
inductive Visit (strict : Bool) (r : Host) (c : Context) (l : Loop)
    (e : Env) (a n : Nat) :
    Nat → List (Entry × V) → World S → Calendars → World S → Calendars → Prop where
  | done (last : lengthAt w a n) : Visit strict r c l e a n n [] w store w store
  | more {j x val xs w store u next t later}
      (length : lengthAt w a n) (lt : j < n) (read : Reads w.heap a (indexKey j) val)
      (bind : project e l.mode w x val)
      (first : Body strict r c l x e w store u next)
      (tail : Visit strict r c l e a n (j+1) xs u next t later) :
      Visit strict r c l e a n j ((x,val)::xs) w store t later

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u : World S}
  {store : Calendars} {l : Loop} {x : Entry} {k : Key} {strict : Bool}
variable {a n j : Nat} {xs : List (Entry × V)}

theorem visit (strict : Bool) (ready : State r c st e w store)
    (items : Available w a n j (xs.map Prod.snd))
    (ok : ∀ b ∈ xs, l.good c st b.1 = true)
    (views : ∀ b ∈ xs, ∀ t, w.extendsHeap t → project e l.mode t b.1 b.2) :
    ∃ t later, Visit strict r c l e a n j xs w store t later ∧ Extension w store t later := by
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



def Iterated (strict : Bool) (r : Host) (c : Context) (l : Loop) (e : Env)
    (w : World S) (store : Calendars) (t : World S) (later : Calendars) :=
  ∃ entries a u z, TemporalRound.Rows (write r e l.mode) w l.entries entries u ∧
    TemporalTypes.Literal r.base u (entries.map Prod.snd) a z ∧
    lengthAt z a l.entries.length ∧ Visit strict r c l e a l.entries.length 0 entries z store t later

theorem iterate (strict : Bool) (ready : State r c st e w store) (ok : l.check c st) :
    ∃ t later, Iterated strict r c l e w store t later ∧ Extension w store t later := by
  obtain ⟨pre,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,bound⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨entries,u,built,wu,shown⟩ := TemporalRound.pack w (prepare ready all)
  have small : (entries.map Prod.snd).length ≤ Arrays.maxLength := by
    rw [List.length_map,built.length]
    exact of_decide_eq_true bound
  obtain ⟨a,z,made,items,uz⟩ := TemporalTypes.literal r.base u small
  rw [List.length_map,built.length] at items
  have wz := same (World.append wu uz) store
  obtain ⟨t,later,steps,last⟩ := visit (l := l) strict (ready.extend wz) items
    (fun b h => TemporalBoundary.each all _ (built.source b h))
    (fun b h _ ex => shown b h _ (World.append uz ex))
  exact ⟨t,later,⟨entries,a,u,z,built,made,(items.2 _ (World.unchanged _)).1,steps⟩,wz.trans last⟩

end JsProof.Test262.TemporalRows
