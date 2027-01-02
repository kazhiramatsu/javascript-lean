import FlowBlockKeysCapture
import FlowBlockKeysCompare

/-!
Rerun the same bounded enumeration after capture. The second pass
must exhaust the stored entries, and the memory allocated by the first
pass is carried into every call. No enumeration order is assumed.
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
open BlockKeys (target)

def again (x : Input) (a : ObjectId) (cells : Memory) (fs : List Entry) :
    Code Realm (List Text) :=
  .read fun h =>
    (isolate (cells,0,fs) (enumerate x (compareOne h a))).bind fun
      | (keys,_,_,[]) => .done keys
      | _ => .blocked "some functions were not called"

theorem again_iff : Trace (again x a cells fs) h ks u ↔
    BlockKeys.Enumerated x ks ∧ BlockKeys.Compared a h ks fs 0 cells ∧ h = u := by
  rw [Trace,trace_iff,again,effect,← trace_iff,← Trace,bind_iff]
  constructor
  · rintro ⟨⟨keys,active,j,rest⟩,_,path,ok⟩
    obtain ⟨walk,rfl⟩ := isolate_trace.mp path
    obtain ⟨order,visits⟩ := enumerate_iff.mp walk
    cases rest with
    | cons => rw [Trace,trace_iff] at ok;cases ok
    | nil =>
      obtain ⟨rfl,rfl⟩ := done_iff.mp ok
      exact ⟨order,compared_iff.mp ⟨_,_,visits⟩,rfl⟩
  · rintro ⟨order,compared,rfl⟩
    obtain ⟨active,j,path⟩ := compared_iff.mpr compared
    exact ⟨(ks,active,j,[]),_,isolate_trace.mpr ⟨enumerate_iff.mpr ⟨order,path⟩,rfl⟩,
      done_iff.mpr ⟨rfl,rfl⟩⟩

def invoke (x : Input) : Code Realm (List Text × List Text × Memory × List Entry) :=
  empty.bind fun a => (capture x a).bind fun ⟨first,m,captured⟩ =>
    (expect a lengthKey (num first.length)).bind fun _ =>
      (again x a m captured).bind fun second => .done (first,second,m,captured)

theorem invoke_iff : Trace (invoke x) EditScripts.initial (ks,more,cells,fs) t ↔
    BlockKeys.Repeated x ks more t cells fs := by
  rw [invoke,bind_iff]
  constructor
  · rintro ⟨a,_,made,next⟩
    obtain ⟨rfl,rfl⟩ := empty_iff.mp made
    obtain ⟨⟨first,m,captured⟩,_,body,rest⟩ := bind_iff.mp next
    obtain ⟨_,size,rest⟩ := then_iff.mp rest
    obtain ⟨length,rfl⟩ := expect_iff.mp size
    obtain ⟨_,_,compared,ret⟩ := bind_iff.mp rest
    obtain ⟨order,called,rfl⟩ := again_iff.mp compared
    obtain ⟨answer,rfl⟩ := done_iff.mp ret
    cases answer
    exact ⟨(capture_iff.mp body).1,(capture_iff.mp body).2,length,order,called⟩
  · intro ok
    exact ⟨target,_,empty_iff.mpr ⟨rfl,rfl⟩,bind_iff.mpr
      ⟨(ks,cells,fs),t,capture_iff.mpr ⟨ok.keys,ok.written⟩,then_iff.mpr
        ⟨_,expect_iff.mpr ⟨ok.length,rfl⟩,bind_iff.mpr
          ⟨more,t,again_iff.mpr ⟨ok.again,ok.called,rfl⟩,done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩⟩

theorem correspondence (hit : Trace (invoke x) EditScripts.initial (ks,more,cells,fs) t) :
    ks = more ∧ fs.length = more.length ∧ ks.Nodup ∧
    ForOf.Lexical.invokeList cells (fs.map Prod.snd) = ForOf.Lexical.answers (ks.map text) :=
  (invoke_iff.mp hit).correspondence

end JsProof.Test262.BlockKeysComposition
