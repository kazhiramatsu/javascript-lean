import FlowTemporalStringLoopWalk
import FlowTemporalOptionsCall
import FlowTemporalOptionsSetup

/-!
The single-call and for-of forms share the same callable and error
observation. Allocate the input array only for the loop form.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOptionsComposition
open Objects Objects.Temporal TemporalOptions
open TemporalInvalid (Site Live Ready)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Flow (Runs)
variable {S : Type} {w t u v : World S} {r : TemporalInvalid.Realm} {strict : Bool}
  {p : TemporalOptions.Program} {sys : Machine S} {i j a : ObjectId} {x : Text}
  {k : Options.Kind} {lookup : Options.Lookup} {s err : Options.Step}
  {order : List Options.Step} {keys : List Options.Field}

open TemporalStringLoop (loop loop_iff walk_preserves)

def body (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalOptions.Program)
    (i j : ObjectId) : ValuesSource → Code S Unit
  | .once x => request strict r p i j x
  | .array xs => loop r (request strict r p i j) xs

theorem body_iff {src : ValuesSource} : Runs sys (body strict r p i j src) w () t ↔
    Body strict r p i j w src t := by
  cases src with
  | once =>
    rw [body,request_iff]
    exact ⟨.one,fun done => by cases done with | one h => exact h⟩
  | array =>
    rw [body,loop_iff (step := Invoke strict r p i j) request_iff]
    constructor
    · rintro ⟨_,_,built,walk⟩; exact .loop built walk
    · intro done
      cases done with | loop built walk => exact ⟨_,_,built,walk⟩

theorem body_preserves {src : ValuesSource} (h : Body strict r p i j w src t) : w.extendsHeap t := by
  cases h with
  | one done => exact request_preserves done
  | loop built walk =>
    exact World.append (TemporalInvalidComposition.array_preserves built)
      (walk_preserves request_preserves walk)

def compile (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalOptions.Program) : Code S Unit :=
  (prepare r p).bind fun pair => body strict r p pair.1 pair.2 p.source

def Executes (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalOptions.Program)
    (w t : World S) : Prop := Trace (compile strict r p) w () t

theorem executes_iff : Executes strict r p w t ↔
    ∃ i j u, Setup r w p i j u ∧ Body strict r p i j u p.source t := by
  rw [Executes,trace_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_⟩,_,start,run⟩
    exact ⟨_,_,_,setup_iff.mp start,body_iff.mp run⟩
  · rintro ⟨i,j,_,start,run⟩
    exact ⟨(i,j),_,setup_iff.mpr start,body_iff.mpr run⟩

theorem preserves (ok : Executes strict r p w t) : w.extendsHeap t := by
  obtain ⟨_,_,_,init,ran⟩ := executes_iff.mp ok
  exact World.append (setup_preserves init) (body_preserves ran)

theorem unique (one : Executes strict r p w t) (two : Executes strict r p w u) : t = u :=
  (TemporalWorld.unique one two).2

theorem execution_iff (ok : Checked p) (live : Live r p.site w) (clean : Clean r w) :
    Executes strict r p w t ↔ Executed strict r p w t := by
  constructor
  · intro ran
    obtain ⟨_,_,_,init,run⟩ := executes_iff.mp ran
    exact ⟨_,_,_,init,context ok live clean init,run,preserves ran⟩
  · rintro ⟨_,_,_,init,_,run,_⟩
    exact executes_iff.mpr ⟨_,_,_,init,run⟩

end JsProof.Test262.TemporalOptionsComposition
