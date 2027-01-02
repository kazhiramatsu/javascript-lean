import FlowKeyedResumeProbe

/-!
This profile checks the prototype of the newly spawned iterator.
Its only observation after the final probe is success in the isolated
helper realm. The converse reconstructs each successful stage.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedResumeMetadataComposition
open Values Objects Flow.Linear KeyedResumeMetadata
open GeneratorMeta (V key repack guarded)
open KeyedIterator (State View nextId iterProto)
open KeyedTableComposition (expect)
open KeyedResume (initial tagKey)
open ObjectBox (World)
open KeyedGate (Trace)
variable {p : KeyedResumeMetadata.Program} {h : World} {strict : Bool}


def File (p : KeyedResumeMetadata.Program) := Trace (program p) () () ()

theorem check_iff : verify p = true ↔ File p := by
  rw [File,Trace,Query.trace,program_eq,verify]
  cases KeyedResumeMetadata.run p with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | some a => cases a;exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem file_iff : File p ↔ Passed p := by
  constructor
  · exact fun ok => sound (check_iff.mpr ok)
  · rintro ⟨id,a,i,b,h,made,spawned,parent,done⟩
    rw [File,Trace,Query.trace,program_eq,KeyedResumeMetadata.run]
    refine repack (KeyedTable.construct_iff.mpr made) ?_
    refine repack (KeyedResume.spawn_iff.mpr spawned) ?_
    refine repack parent ?_
    exact repack (x := ()) (by rw [decide_eq_true rfl];rfl) (examine_complete done)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith KeyedResumeMetadata.lexAll strict effective ts ∧
    KeyedResumeMetadata.parse ts = some p ∧ File p

theorem pass_iff {src : String} : Pass strict src ↔ KeyedResumeMetadata.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem passBoth {src header body : String} {ts : KeyedResumeMetadata.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedResumeMetadata.lexAll body = .ok ts) (read : KeyedResumeMetadata.parse ts = some p)
    (yes : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith KeyedResumeMetadata.lexAll bind comment lex mode,read,check_iff.mp yes⟩

end JsProof.Test262.KeyedResumeMetadataComposition
