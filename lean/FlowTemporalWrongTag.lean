import FlowTemporalWrongClassify

/-!
Invert successful display conversions using a callback that refuses
all accessor invocations. A normal read under this callback is a pure
read for every callback. The one callable display method reads the
receiver's toStringTag and must return a primitive string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrongComposition
open Objects Objects.Temporal TemporalWrong
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Part Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open Like (Target Route)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v opt : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j fn getter ctor : ObjectId} {a : Attempt}
  {strict dynamic enabled : Bool} {p : TemporalWrong.Program} {g : Group}
  {route : Route} {target : Target} {k : Part} {fields : List Part} {fault : Fault}
  {xs ys : List Attempt} {vs : List V} {rows : List Row} {label : Text}


open TemporalWorld (ReadsAt refuse)
open Conversion (Attempts)

variable {keyName : Key} {after : Heap S} {value : V}

def Tag (w : World S) (i : ObjectId) (value : V) :=
  ∃ tag, ReadsAt 2 w i Tagging.tagKey tag ∧
    Tagging.render (Tagging.builtin false {}) tag = value

theorem normal_read (ok : Objects.get refuse w.heap i keyName (.object i) 2 =
    some (.normal value,after)) : after = w.heap ∧ ReadsAt 2 w i keyName value := by
  obtain ⟨hit,path,read⟩ := get_iff.mpr ok
  obtain ⟨eq,all⟩ := TemporalWorld.read_any read
  exact ⟨eq,fun call => ⟨hit,path,all call⟩⟩

theorem tag_normal (called : (display fn refuse).call w.heap (.object fn) (.object i) [] =
    some (.normal value,after)) : after = w.heap ∧ Tag w i value := by
  dsimp only [display] at called
  rw [ite_eq_left ⟨rfl,rfl⟩] at called
  obtain ⟨⟨x,next⟩,read,done⟩ := Assign.bind_some_iff.mp called
  cases x with
  | normal tag =>
    cases done
    obtain ⟨same,seen⟩ := normal_read (w:=w) read
    exact ⟨same,tag,seen,rfl⟩
  | _ => cases done

theorem tag_call (ok : Tag w i value) (call : Calls S) (fn : ObjectId) :
    (display fn call).call w.heap (.object fn) (.object i) [] = some (.normal value,w.heap) := by
  obtain ⟨tag,seen,rfl⟩ := ok
  dsimp only [display]
  rw [ite_eq_left ⟨rfl,rfl⟩,get_iff.mp (seen call)]
  rfl

theorem tag_is_primitive (ok : Tag w i value) : Conversion.IsPrimitive value := by
  obtain ⟨tag,_,rfl⟩ := ok
  cases tag with
  | primitive d => cases d <;> trivial
  | _ => trivial

theorem accepted (ok : Attempts (display fn refuse) w.heap i keyName (.normal (some value),after)) :
    after = w.heap ∧ ReadsAt 2 w i keyName (.object fn) ∧ Tag w i value := by
  obtain ⟨_,method,_,read,valid,called⟩ := ok.accepted
  obtain ⟨rfl,seen⟩ := normal_read (w:=w) read
  have eq : method = .object fn := of_decide_eq_true valid
  subst method
  obtain ⟨eq,tag⟩ := tag_normal (w:=w) called
  exact ⟨eq,seen,tag⟩

theorem skipped (ok : Attempts (display fn refuse) w.heap i keyName (.normal none,after)) :
    after = w.heap ∧ ∃ value, ReadsAt 2 w i keyName value ∧ value ≠ .object fn := by
  obtain ⟨method,mid,read,why⟩ := ok.fallback
  obtain ⟨rfl,seen⟩ := normal_read (w:=w) read
  rcases why with ⟨no,rfl⟩ | ⟨yes,j,called⟩
  · exact ⟨rfl,method,seen,fun eq => Bool.false_ne_true (no.symm.trans (decide_eq_true eq))⟩
  · have eq : method = .object fn := of_decide_eq_true yes
    subst method
    have bad := tag_is_primitive (tag_normal (w:=w) called).2
    exact bad.elim

end JsProof.Test262.TemporalWrongComposition
