import FlowBlockKeysCollect

/-!
The array is fresh on entry. Read every stored index and the final
length from the updated realm. An empty enumeration still constructs
and returns its own array.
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

open Objects.Assign (lengthKey)

def gather (x : Input) (a : ObjectId) : Code Realm (List Text) :=
  .read fun h =>
    (isolate (h,initial,0) (enumerate x (collectOne a))).bind fun pair =>
      .write pair.2.1 (.done pair.1)

theorem gather_trace : Trace (gather x a) h ks u ↔
    BlockKeys.Enumerated x ks ∧ BlockKeys.Appended a ks 0 initial h u := by
  rw [gather,Trace,trace_iff,effect,← trace_iff,← Trace,bind_iff,← gather_iff]
  constructor
  · rintro ⟨⟨keys,t,cells,index⟩,_,body,ret⟩
    rw [Trace,isolate_trace] at body
    obtain ⟨order,visits⟩ := enumerate_iff.mp body.1
    rw [Trace,trace_iff] at ret
    cases ret
    exact ⟨order,cells,index,visits⟩
  · rintro ⟨order,cells,index,visits⟩
    exact ⟨(ks,u,cells,index),h,isolate_trace.mpr
      ⟨enumerate_iff.mpr ⟨order,visits⟩,rfl⟩,trace_iff.mpr rfl⟩

def returned (x : Input) : Code Realm ObjectId :=
  empty.bind fun i => (gather x i).bind fun keys =>
    (expect i lengthKey (num keys.length)).bind fun _ =>
      (contents i 0 keys).bind fun _ => .done i

theorem returned_iff :
    Trace (returned x) h a u ↔ ∃ ks, BlockKeys.Returned x h a u ks := by
  rw [returned,bind_iff]
  constructor
  · rintro ⟨i,_,made,next⟩
    obtain ⟨id,rfl⟩ := empty_iff.mp made
    obtain ⟨keys,_,walk,rest⟩ := bind_iff.mp next
    obtain ⟨order,writes⟩ := gather_trace.mp walk
    obtain ⟨_,size,rest⟩ := then_iff.mp rest
    obtain ⟨len,rfl⟩ := expect_iff.mp size
    obtain ⟨_,values,ret⟩ := then_iff.mp rest
    obtain ⟨all,rfl⟩ := contents_iff.mp values
    obtain ⟨rfl,rfl⟩ := done_iff.mp ret
    exact ⟨keys,order,id,writes,len,all⟩
  · rintro ⟨keys,order,id,writes,len,all⟩
    exact ⟨a,_,empty_iff.mpr ⟨id,rfl⟩,bind_iff.mpr
      ⟨keys,u,gather_trace.mpr ⟨order,writes⟩,then_iff.mpr
        ⟨_,expect_iff.mpr ⟨len,rfl⟩,then_iff.mpr
          ⟨_,contents_iff.mpr ⟨all,rfl⟩,done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩⟩

theorem projected (ran : Trace (returned x) h a u) :
    h.node a = none ∧ ∃ ks, BlockKeys.Stored u a 0 ks ∧ ks.Nodup ∧
      ∀ k, k ∈ ks ↔ Objects.ForIn.Visible x.heap (some 0) k := by
  obtain ⟨ks,result⟩ := returned_iff.mp ran
  exact ⟨result.exact.1,ks,result.exact.2⟩

end JsProof.Test262.BlockKeysComposition
