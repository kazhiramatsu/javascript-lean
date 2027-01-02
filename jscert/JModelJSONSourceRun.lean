import JModelJSONReadRun
import Test262JSONOriginLinks

/-!
Origin-sensitive runs use the actual fragment from the source. The
heap links and closure of the recorded table follow from capture.
The 2026 callback gets this edition, not an arbitrary record table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONSourceRun
open Test262 Objects
open JSONOrigin (Fragment Captured Complete Linked)
open GeneratorMeta (V Store)
open Values (Text)
variable {S : Type} {body : Text} {live h : Store} {root : V} {f : Fragment}

def Source (live : Store) (body : Text) (root : V) (h : Store) (f : Fragment) :=
  JSONShift.Validated body ∧ JSONReadRun.Actual live body root h ∧ Captured h root body f

theorem captured (read : Source live body root h f) :
    Complete h f.rows ∧ Linked h f.rows f.root :=
  read.2.2.complete

theorem row {i node} (read : Source live body root h f)
    (hit : JSONOrigin.lookup f.rows i = some node) : Linked h f.rows node :=
  (captured read).1 hit

def Run (live : Store) (body : Text) (root : V) (h : Store) (f : Fragment)
    (ops : Reviver.Ops S) (extra : S) (out : Outcome S V) :=
  Source live body root h f ∧
    JSONEffect.Emit (JSONRevive.start ops 64 f.edition 0 root) (JSONReviver.initial h extra) out

theorem run {ops : Reviver.Ops S} {extra out} {P : Prop} :
    (Run live body root h f ops extra out ∧ P) ↔
      JSONGrammar.Valid body ∧ JSONAmbient.Actual live body root h ∧
      Captured h root body f ∧ Complete h f.rows ∧ Linked h f.rows f.root ∧
      Reviver.Starts ops 64 f.edition 0 (JSONReviver.initial h extra) root out ∧ P := by
  constructor
  · rintro ⟨⟨read,start⟩,more⟩
    obtain ⟨closed,linked⟩ := captured read
    exact ⟨JSONShift.validated.mp read.1,JSONReadRun.actual.mp read.2.1,
      read.2.2,closed,linked,JSONRevive.run.mp start,more⟩
  · rintro ⟨syntaxOk,parse,origin,_,_,go,more⟩
    exact ⟨⟨⟨JSONShift.validated.mpr syntaxOk,JSONReadRun.actual.mpr parse,origin⟩,
      JSONRevive.run.mpr go⟩,more⟩

end JsProof.JSCert.Registered.JSONSourceRun
