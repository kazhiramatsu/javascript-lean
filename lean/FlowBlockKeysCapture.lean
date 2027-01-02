import FlowBlockKeysCollect

/-!
For each emitted key, allocate and push one function. Capture the
address of that iteration's binding, not a copy of the value. The
suffix may append further entries but does not overwrite the prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockKeysComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff done_iff bind_iff unique)
open Values (Text)
open GeneratorMeta (V num)
open Objects (ObjectId Key)
open EditScripts (Realm)
open ForOf.Lexical (Memory Closure)
open BlockKeys (Entry Input text request method initial)
variable {h t u : Realm} {a i n : Nat} {key : Key} {v : V} {x : Input}
  {m cells : Memory} {ks more : List Text} {fs : List Entry} {input : Text}
  {p : BlockKeys.Program} {strict : Bool}

open AnnexIteration (visits)
abbrev CollectionFn := Realm × Memory × Nat × List Entry
variable {seen : List Entry} {out : CollectionFn}

def saved (m : Memory) (i : ObjectId) : Entry := (i,⟨m.fresh [] false,.returning⟩)

def captureOne (a : ObjectId) (k : Text) : Code CollectionFn Unit :=
  .read fun ⟨h,m,n,seen⟩ =>
    (isolate h (capturePush a n)).bind fun pair =>
      .write (pair.2,m.bind false (text k),n+1,seen ++ [saved m pair.1]) (.done ())

theorem captureOne_iff : Trace (captureOne a input) (h,m,n,seen) () out ↔
    ∃ i t u, BlockKeys.Captured h a n i u t ∧
      out = (u,m.bind false (text input),n+1,seen ++ [saved m i]) := by
  rw [Trace,trace_iff,captureOne,effect,← trace_iff,← Trace,bind_iff]
  constructor
  · rintro ⟨⟨i,u⟩,_,ran,rest⟩
    obtain ⟨t,path⟩ := capturePush_iff.mp (isolate_trace.mp ran).1
    rw [Trace,trace_iff] at rest; cases rest
    exact ⟨i,t,u,path,rfl⟩
  · rintro ⟨i,t,u,call,rfl⟩
    exact ⟨(i,u),_,isolate_trace.mpr ⟨capturePush_iff.mpr ⟨t,call⟩,rfl⟩,
      trace_iff.mpr rfl⟩

theorem saved_after (path : Trace (visits (captureOne a) ks) (h,m,n,seen) () out) :
    ∃ t cells k fs, BlockKeys.Saved a ks n m h (t,cells,fs) ∧
      out = (t,cells,k,seen ++ fs) := by
  induction ks generalizing h m n seen with
  | nil =>
    obtain ⟨_,rfl⟩ := done_iff.mp path
    exact ⟨h,m,n,[],.nil,by rw [List.append_nil]⟩
  | cons k ks ih =>
    rw [visits,then_iff] at path
    obtain ⟨_,head,tail⟩ := path
    obtain ⟨i,_,_,push,rfl⟩ := captureOne_iff.mp head
    obtain ⟨t,cells,j,fs,rest,last⟩ := ih tail
    rw [List.append_assoc] at last
    exact ⟨t,cells,j,saved m i :: fs,.cons push rest,last⟩

theorem saved_before (path : BlockKeys.Saved a ks n m h (t,cells,fs)) (seen : List Entry) :
    ∃ j, Trace (visits (captureOne a) ks) (h,m,n,seen) () (t,cells,j,seen ++ fs) := by
  induction ks generalizing h m n seen fs with
  | nil =>
    cases path
    rw [List.append_nil]
    exact ⟨_,done_iff.mpr ⟨rfl,rfl⟩⟩
  | cons k ks ih =>
    cases path with
    | @cons _ _ i _ _ _ _ _ _ _ _ push tail =>
      obtain ⟨j,rest⟩ := ih tail (seen ++ [saved m i])
      rw [List.append_assoc] at rest
      exact ⟨j,then_iff.mpr ⟨_,captureOne_iff.mpr ⟨_,_,_,push,rfl⟩,rest⟩⟩

def capture (x : Input) (a : ObjectId) : Code Realm (List Text × Memory × List Entry) :=
  .read fun h =>
    (isolate (h,initial,0,[]) (enumerate x (captureOne a))).bind fun pair =>
      .write pair.2.1 (.done (pair.1,pair.2.2.1,pair.2.2.2.2))

theorem capture_iff : Trace (capture x a) h (ks,cells,fs) t ↔
    BlockKeys.Enumerated x ks ∧ BlockKeys.Saved a ks 0 initial h (t,cells,fs) := by
  rw [Trace,trace_iff,capture,effect,← trace_iff,← Trace,bind_iff]
  constructor
  · rintro ⟨⟨keys,r⟩,_,path,endPath⟩
    obtain ⟨order,walk⟩ := enumerate_iff.mp (isolate_trace.mp path).1
    obtain ⟨_,_,_,_,written,rfl⟩ := saved_after walk
    rw [Trace,trace_iff] at endPath
    cases endPath
    exact ⟨order,written⟩
  · rintro ⟨order,written⟩
    obtain ⟨j,walk⟩ := saved_before written []
    exact ⟨(ks,t,cells,j,fs),_,isolate_trace.mpr ⟨enumerate_iff.mpr ⟨order,walk⟩,rfl⟩,
      trace_iff.mpr rfl⟩

end JsProof.Test262.BlockKeysComposition
