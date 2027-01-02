import JModelAsyncMachine
import FlowClassIndexedResult
import FlowSeries
import ObjectIteratorIndexedDrain

/-!
Each active request reads done and value. The terminal request reads only done. Splitting the input carries the live cursor and the result heap across the boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorDense
open Test262 Objects
open AsyncMachine (Ends relation)
open Iteration.Indexed (World Layout plain Collected collect start)
open Flow.IndexedLoop (take resume expect resume_iff take_iff expect_iff)
open Flow.Linear (Code)
variable {S : Type} {w t : World S} {p : Layout} {xs ys : List Objects.Value} {x : Objects.Value}
def stop (p : Layout) : Code (World S) Unit :=
  (resume p).bind fun i => expect i IteratorResult.doneKey (.primitive (.flag true))

theorem stop_iff :
    Ends (stop p) w () t ↔ Collected (plain p) w [] t := by
  rw [stop,AsyncMachine.bind]
  constructor
  · rintro ⟨j,u,step,last⟩
    obtain ⟨done,rfl⟩ := expect_iff.mp (relation.mp last)
    exact .stop (resume_iff.mp (relation.mp step)) done
  · intro path
    cases path with
    | stop step done =>
      exact ⟨_,_,relation.mpr (resume_iff.mpr step),relation.mpr (expect_iff.mpr ⟨done,rfl⟩)⟩

def walk (p : Layout) (xs : List Objects.Value) : Code (World S) Unit :=
  (Flow.Series.compile (take p) xs).bind fun _ => stop p

theorem cut :
    Ends (walk p (xs ++ ys)) w () t ↔
      ∃ u, Ends (Flow.Series.compile (take p) xs) w () u ∧ Ends (walk p ys) u () t := by
  rw [walk,AsyncMachine.bind]
  constructor
  · rintro ⟨⟨⟩,_,path,last⟩
    obtain ⟨u,ran,tail⟩ := Flow.Series.trace_append.mp path
    exact ⟨u,ran,AsyncMachine.bind.mpr ⟨(),_,tail,last⟩⟩
  · rintro ⟨u,ran,rest⟩
    obtain ⟨⟨⟩,_,tail,last⟩ := AsyncMachine.bind.mp rest
    exact ⟨(),_,Flow.Series.trace_append.mpr ⟨u,ran,tail⟩,last⟩

theorem walk_iff :
    Ends (walk p xs) w () t ↔ Collected (plain p) w xs t := by
  induction xs generalizing w with
  | nil =>
    rw [walk,AsyncMachine.bind,← stop_iff]
    constructor
    · rintro ⟨⟨⟩,_,start,finish⟩
      cases Flow.Series.empty.mp (relation.mp start)
      exact finish
    · exact fun h => ⟨(),_,relation.mpr .done,h⟩
  | cons v xs ih =>
    rw [show v::xs = [v] ++ xs from rfl,cut]
    constructor
    · rintro ⟨_,ran,rest⟩
      obtain ⟨_,one,empty⟩ := Flow.Series.cons.mp (relation.mp ran)
      cases Flow.Series.empty.mp empty
      obtain ⟨i,next,active,read⟩ := take_iff.mp one
      exact .more next active read (ih.mp rest)
    · intro path
      cases path with
      | more step live value rest =>
        exact ⟨_,relation.mpr (Flow.Series.cons.mpr ⟨_,take_iff.mpr ⟨_,step,live,value⟩,
          Flow.Series.empty.mpr rfl⟩),ih.mpr rest⟩

end JsProof.JSCert.Registered.IteratorDense
