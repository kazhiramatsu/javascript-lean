import JModelJSONReadRun
import Test262JSONInherited
import Test262JSONWrapper

/-!
Two different prototype boundaries. Deleting a selected key exposes
the inherited value to a two-hop Get. Root allocation instead installs
an own empty key even when the prototype has a setter at that key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONPrototypeFile
open Test262 Objects
open GeneratorMeta (Store)
open AsyncMachine (Ends)
open JSONAmbient (substitute)
open JSONInherited (Installed Phase)
open IsolatedRead (demand)

def Inherited (p : JSONInherited.Program) :=
  ∃ d live i input out,
    Ends (demand p.literal.eval) () d () ∧ Installed (.primitive d) p.site live ∧
    JSONShift.Validated p.source ∧ JSONHeap.Created input ∧
    JSONReadRun.Actual live p.source (.object i) (substitute live input) ∧
    JSONRevive.Both (JSONInherited.world p input) 64 0
      (JSONReviver.initial (substitute live input) Phase.ready) (.object i) out ∧
    JSONInherited.Final p (.primitive d) i out

theorem inherited_iff {p} : Inherited p ↔ JSONInherited.Verified p := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr ?_ (and_congr .rfl (and_congr JSONShift.validated
      (and_congr .rfl (and_congr JSONReadRun.actual (and_congr JSONRevive.both .rfl)))))
  rw [IsolatedRead.trace,IsolatedRead.asked]

def read (p : JSONInherited.Program) (calls : Calls Unit) (i : ObjectId) :
    Flow.Linear.Code Store (Objects.Completion Objects.Value) :=
  .action (fun h => Objects.get calls h i p.site.key (.object i) 2) "inherited JSON read"

theorem fallback {p} (h : Inherited p) :
    ∃ d i, ∃ image : Store, ∃ o,
      p.literal.eval = some d ∧ image.node i = some o ∧ o.own p.site.key = none ∧
      o.prototype = some p.site.id ∧
      ∀ calls, Ends (read p calls i) image (.normal (.primitive d)) image := by
  obtain ⟨d,_,i,_,_,literal,_,_,_,_,_,final⟩ := h
  rw [IsolatedRead.trace,IsolatedRead.asked] at literal
  cases final with
  | inherited _ missing get _ _ _ _ =>
    obtain ⟨o,node,absent,parent⟩ := missing
    exact ⟨d,i,_,o,literal,node,absent,parent,fun c =>
      ImmutableMachine.action.mpr (get_iff.mp (get c))⟩

theorem inherited {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONInherited.Pass strict src ↔ Accepted sys s JSONInherited.lexAll JSONInherited.parse strict src Inherited := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,inherited_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,inherited_iff.mp d⟩⟩

open JSONWrapper (expected empty parent live world result Inspected)

def Wrapper (p : JSONWrapper.Program) :=
  Properties.Applied {} empty {setter := some (some 2)} parent ∧
  ∃ input, JSONShift.Validated p.source ∧ JSONReadRun.Actual live p.source (expected p) input ∧
    JSONRevive.Both (world input) 64 0 (JSONReviver.initial input (none : Option ObjectId))
      (expected p) (.normal .undef,result input (expected p)) ∧
    Inspected p (result input (expected p)) input.nodes.length

theorem wrapper_iff {p} : Wrapper p ↔ JSONWrapper.Verified p :=
  and_congr .rfl (exists_congr fun _ => and_congr JSONShift.validated
    (and_congr JSONReadRun.actual (and_congr JSONRevive.both .rfl)))

theorem wrapper {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONWrapper.Pass strict src ↔ Accepted sys s JSONWrapper.lexAll JSONWrapper.parse strict src Wrapper := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,wrapper_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,wrapper_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONPrototypeFile
