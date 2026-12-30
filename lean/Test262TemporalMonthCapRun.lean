import Test262TemporalMonthCapLoop

/-!
Run the blocks in the same world. Require a complete reference
window even for one-element tables and exhibit a concrete live realm.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthCap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthCap
open MonthReference (Period Chosen Complete periods complete)
open TemporalMonthBound (Mode site)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalMonthBound (LiteralObject OptionsObject CaughtTrace literal option allocateError)
open TemporalMonthReference (Instance host)
open TemporalLunarDelta (Preserves exposed factory)

variable {s : Civil.System} {xs : List Period} {k : Kind} {a : Entry} {q : Query}
variable {S : Type} {r : Realm} {w u t : World S} {i j n : Nat}
variable {h h' : Heap S} {vs : List Objects.Value} {v : Objects.Value} {rs : List Entry}
variable {p : Program} {bs : List Block}

inductive Trace (strict : Bool) (r : Realm) (s : Civil.System) (xs : List Period) :
    World S → List Block → World S → Prop where
  | done {w : World S} : Trace strict r s xs w [] w
  | more {w u t : World S} {b : Block} {tail} : Cycle strict r s xs b w u →
    Trace strict r s xs u tail t → Trace strict r s xs w (b::tail) t

theorem trace (strict : Bool) (live : Live r site w) (full : Complete s xs)
    (ok : bs.all (checkWith s xs)) : ∃ t, Trace strict r s xs w bs t ∧ w.extendsHeap t := by
  induction bs generalizing w with
  | nil => exact ⟨w,.done,World.unchanged w⟩
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨u,first,e⟩ := cycle strict live full ok.1
    obtain ⟨t,rest,f⟩ := ih (live.preserved e) ok.2
    exact ⟨t,.more first rest,World.append e f⟩

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) :=
  ∃ xs, Complete p.system xs ∧ Trace strict r p.system xs w p.blocks t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  p.blocks.isEmpty = false ∧ ∀ (S : Type) (r : Realm) (w : World S),
    Live r site w → ∃ t, Executed strict r p w t

theorem verified (ok : check p) (strict : Bool) : Verified strict p := by
  unfold check at ok
  cases data : periods p.system with
  | none => rw [data] at ok; cases ok
  | some xs =>
    rw [data] at ok
    rw [Bool.and_eq_true,Bool.not_eq_true'] at ok
    refine ⟨ok.1,?_⟩
    intro S r w live
    have full := complete data
    obtain ⟨t,h,e⟩ := trace strict live full ok.2
    exact ⟨t,xs,full,h,e⟩

theorem realized {strict : Bool} (ok : Verified strict p) :
    ∃ r, ∃ w t : World Unit, Live r site w ∧ Executed strict r p w t := by
  have initial := TemporalInvalid.Example.live site
  obtain ⟨t,ex⟩ := ok.2 _ _ _ initial
  exact ⟨_,_,t,initial,ex⟩

end JsProof.Test262.TemporalMonthCap
