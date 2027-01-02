import FlowTypedCtorSubclassBirth
import FlowTypedSequenceCollect
import FlowTypedSpeciesSelect

/-! The only subclass constructor call uses the spread argument.
A separate species-selection control throws. The actual conversion
copies directly and obtains the intrinsic ArrayBuffer prototype. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorSubclassComposition
open TypedCtorSubclass
open Heritage (World)
open Classes (Installed)
open DataViewFlow (Trace)
open Flow.Linear (Code machine expansion effect fetch sequence)
open TypedIntrinsic (Read trace_iff dispatch dispatches)
open GeneratorMeta (V)
variable {p : TypedCtorSubclass.Program} {w t : World} {c : Installed} {g i n : Nat}
open Objects.Iteration (Indexed.plain)
open TypedCtorBacked.Buffer (calls before sourceSpecies)
open TypedCtorBackedComposition (origin origin_iff copy copy_iff)
open Objects.SpeciesConstructor (Selected)

def Forwarded (n : Nat) :=
  (∀ call, Read call (locals n) 2 slot 1 (.normal (.object 1)) (locals n)) ∧
  (arguments n).own Objects.Assign.lengthKey = some (Objects.Arguments.size 1) ∧
  (arguments n).own (Objects.Assign.indexKey 0) = some (.fresh (value n)) ∧
  Trace (Flow.TypedSequence.drain (Objects.Iteration.Indexed.plain layout) 2)
    (iter n) [value n] (done n).2

theorem forwarded_iff : Forwarded n ↔ TypedCtorSubclass.Spread n := by
  constructor
  · rintro ⟨got,len,cell,items⟩
    exact ⟨fun call => trace_iff.mp (got call),len,cell,(Flow.TypedSequence.drain_iff.mp items).1⟩
  · intro source
    exact ⟨fun call => trace_iff.mpr (source.lookup call),source.length,source.valueAt,
      Flow.TypedSequence.drain_iff.mpr ⟨source.collected,Nat.lt_succ_self 1⟩⟩

def Probe :=
  Trace (Flow.SpeciesSelection.select (sourceSpecies false) (dispatch (calls false)) 0)
    (before false) (.throwValue (.object 9)) (before false)

theorem probe_iff : Probe ↔
    Selected (sourceSpecies false) (before false) 0 (.throwValue (.object 9),before false) := by
  rw [Probe,Trace,Flow.VM.execution_iff,Flow.SpeciesSelection.select_iff
    (ops:=sourceSpecies false) (dispatches (calls false)),Objects.SpeciesConstructor.run_iff]

def Origin (p : TypedCtorSubclass.Program) :=
  Forwarded p.bytes ∧
  (∃ w c g i t, Born p.bytes w c g i t ∧ Returned p.before i t (.normal (.object i),t.heap) ∧
    Returned p.after i t (didThrow t)) ∧ Probe

theorem source_iff : Origin p ↔ TypedCtorSubclass.Origin p := by
  constructor
  · rintro ⟨args,⟨w,c,g,i,t,born,returned,thrown⟩,probe⟩
    exact ⟨forwarded_iff.mp args,⟨w,c,g,i,t,born_iff.mp born,returned_iff.mp returned,
      returned_iff.mp thrown⟩,probe_iff.mp probe⟩
  · intro proof
    obtain ⟨w,c,g,i,t,born,returned,thrown⟩ := proof.newBuffer
    exact ⟨forwarded_iff.mpr proof.spread,⟨w,c,g,i,t,born_iff.mpr born,
      returned_iff.mpr returned,returned_iff.mpr thrown⟩,probe_iff.mpr proof.counterfactual⟩

def Checked (p : TypedCtorSubclass.Program) :=
  Origin p ∧ p.bytes ≤ 1024 ∧ (p.proto = .ordinary ∧ p.constructor = .ordinary) ∧
  Trace (origin false p.bytes .uint8) () () () ∧
  ∀ le, Trace (copy false p.bytes .uint8 .int8 le) () () ()

theorem checked_iff : Checked p ↔ Passed p := by
  constructor
  · rintro ⟨first,bound,metadata,source,results⟩
    exact ⟨source_iff.mp first,bound,metadata,fun le => (copy_iff (origin_iff.mp source)).mp
      (results le)⟩
  · intro proof
    exact ⟨source_iff.mpr proof.source,proof.size,proof.chosen,
      origin_iff.mpr (proof.copied false).source,
      fun le => (copy_iff (proof.copied le).source).mpr (proof.copied le)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCtorSubclass.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedCtorSubclass.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedCtorSubclassComposition
