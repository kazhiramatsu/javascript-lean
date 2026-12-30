import Test262TemporalMonthGridCell

/-!
Evaluate array elements in order. When destructuring, read each element against the live length and close the iterator as soon as the last binding is initialized.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Realm Source Live Converted Obtained)
open TemporalWeekGrid (Home Extra Receiver)
open TemporalLex (Reader take word)
open GeneratorMeta (key V ascii)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalWeekGrid (Origin project projected)
open Projection (Scalar)
variable {S : Type} {w u t z : World S} {i j d k : ObjectId} {s : Site} {r : Realm}
  {e : Extra} {a : Row} {v y : Payload} {strict : Bool} {p : Program}

inductive Built (strict : Bool) (r : Realm) (d : ObjectId) :
    World S → List Row → World S → List Cell → Prop where
  | done {w : World S} : Built strict r d w [] w []
  | more {w u t z : World S} {a : Row} {v y : Payload} {i j : ObjectId} {xs cs} :
      Early strict r w a v i u → Entry d u a i j t → Built strict r d t xs z cs →
      Built strict r d w (a::xs) z (⟨a,v,y,i,j⟩::cs)

theorem build (strict : Bool) (d : ObjectId) {xs : List Row} (home : Home r e s w)
    (ok : xs.all (correct s) = true) :
    ∃ t cs, Built strict r d w xs t cs ∧ w.extendsHeap t ∧ cs.length = xs.length ∧
      ∀ c ∈ cs, Ready r s t c := by
  induction xs generalizing w with
  | nil => exact ⟨_,[],.done,World.unchanged _,rfl,by intro _ m; cases m⟩
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨v,y,good⟩ := valid ok.1
    obtain ⟨i,u,pre,saved,one⟩ := prepare strict home.live good
    obtain ⟨j,t,arr,slots,two⟩ := entry d i u good
    have ext := World.append one two
    obtain ⟨z,cs,done,more,len,ready⟩ := ih (home.keep ext) ok.2
    refine ⟨_,⟨a,v,y,i,j⟩::cs,.more pre arr done,World.append ext more,?_,?_⟩
    · rw [List.length_cons,List.length_cons,len]
    intro c m
    cases m with
    | head => exact Ready.keep ⟨good,savedLater saved two,slots⟩ more
    | tail _ h => exact ready c h

/-- A binding pattern consumes exactly as many elements as it contains.
    It closes before another next call. The pristine array iterator has
    no return method, so exhaustion is not observed by this pattern. -/
inductive Take (w : World S) (a n : Nat) : Nat → List V → Prop where
  | close : Take w a n n []
  | bind {x xs i} : Reads w.heap a lengthKey (number n) → i < n →
      Reads w.heap a (indexKey i) x → Take w a n (i+1) xs → Take w a n i (x::xs)

theorem destructure {vs : List V} {n pos : Nat} (h : Available w i n pos vs) :
    Take w i n pos vs := by
  induction vs generalizing pos with
  | nil =>
    have eq : pos = n := h.1
    rw [eq]; exact .close
  | cons x xs ih =>
    obtain ⟨len,get⟩ := h.2 _ (World.unchanged _)
    have lt : pos < n := by
      have eq : pos + (xs.length+1) = n := h.1
      rw [← eq,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    exact .bind len lt (get 0 x rfl) (ih (h.next (World.unchanged _)))

def Destructured (w : World S) (c : Cell) :=
  if c.row.nested then
    Take w c.entry (c.row.data c.receiver).length 0 (c.row.data c.receiver)
  else c.receiver = c.entry

theorem unpack {c : Cell} (ready : Ready r s w c) : Destructured w c := by
  have h := ready.access
  unfold Destructured
  unfold Access at h
  generalize c.row.nested = b at h ⊢
  cases b
  · exact h
  · exact destructure h

end JsProof.Test262.TemporalMonthGrid
