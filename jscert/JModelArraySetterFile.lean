import JModelArraySetterHistory
import JModelPipeline

/-! Connect one source and its parsed commands to the closure table,
mode restrictions and entire setter-aware trace. The search-only path
never invokes callbacks and the callback path cannot expose intrinsics. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySetterVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence insist runs_iff effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Test262.SetterScripts (V Realm Registry Machine State)
open Test262.SearchEffects.HookFlow (Code ResultCode)
variable {entries : Registry} {h t u : Realm} {i : ObjectId} {k : Key} {v : V}
open SetterScripts (Expect Scalar Intrinsic)
open CallbackScripts (Table)
open Flow.Linear.Gate (allow found)
variable {m z : SetterScripts.Machine} {fs : Table}

open SetterScripts (Statement)
variable {xs ys : List Statement}

theorem registered {p} (ok : Trace fs m (xs ++ .define p :: ys) z) :
    ∃ before after i o next, Trace fs m xs before ∧ Runs machine (install p) before () after ∧
      SearchEffects.lookup before.heap p.object = some (.object i) ∧
      before.heap.node i = some o ∧ o.own p.key = none ∧
      after.heap.node i = some next ∧ next.own p.key = some (p.descriptor before.heap) ∧
      SetterScripts.resolve (p.setter before.heap).1 after.entries = some p.target ∧
      (p.getter before.heap).1 ≠ (p.setter before.heap).1 ∧ Trace fs after ys z := by
  obtain ⟨before,after,past,placed,future⟩ := select.mp ok
  obtain ⟨i,o,next,base,old,empty,node,owned,resolved,diff⟩ := pair (p:=p) placed
  exact ⟨_,_,_,_,_,past,placed,base,old,empty,node,owned,resolved,diff,future⟩

theorem inspected {neg expected}
    (ok : Trace fs m (xs ++ .readArray k neg expected :: ys) z) :
    ∃ before x post next, Trace fs m xs before ∧
      Runs machine (load before.entries ArrayScripts.arrayCtor k) before.heap (.normal x) post ∧
      Get (SetterScripts.total before.entries) before.heap ArrayScripts.arrayCtor k
        (.object ArrayScripts.arrayCtor) before.heap.nodes.length (.normal x,post) ∧
      Runs machine (compare x neg expected) post () next ∧ Trace fs {before with heap := next} ys z := by
  obtain ⟨before,after,past,hit,future⟩ := select.mp ok
  obtain ⟨x,post,next,read,got,seen,rfl⟩ := statement.mp hit
  refine ⟨_,_,_,_,past,?_,got,?_,future⟩
  · rw [runs_iff,load_effect]
    exact read
  · rw [runs_iff,compare_effect,seen]
    rfl

def Checked (xs : List Statement) :=
  SetterScripts.admitted xs = true ∧
  (xs.any Statement.lookup = true → ∀ c want, Statement.observe c want ∉ xs) ∧
  (xs.any Statement.lookup = false → ∀ name k b, Statement.expose name k b ∉ xs) ∧
  ∃ fs start z, Runs machine (hoist xs) SearchEffects.initial fs start ∧ Trace fs ⟨start,[]⟩ xs z

theorem checked_iff : Checked xs ↔ SetterScripts.Completes xs := by
  constructor
  · rintro ⟨valid,_,_,fs,start,z,init,done⟩
    exact ⟨valid,_,_,_,hoisted.mp init,trace_iff.mp done⟩
  · rintro ⟨valid,fs,start,z,init,done⟩
    exact ⟨valid,SetterScripts.search_excludes_callbacks valid,SetterScripts.callbacks_exclude_builtins valid,
      _,_,_,hoisted.mpr init,trace_iff.mpr done⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {first : W} {src : String} {strict : Bool} :
    SetterScripts.Pass strict src ↔
    ∃ a b, Accepted sys first (AccessorScan.lexCut a b) SetterScripts.parse strict src Checked := by
  constructor
  · rintro ⟨a,b,ts,ss,lex,parsed,done⟩
    exact ⟨a,b,accepted_iff.mpr ⟨ts,ss,lex,parsed,checked_iff.mpr done⟩⟩
  · rintro ⟨a,b,proof⟩
    obtain ⟨ts,ss,lex,parsed,done⟩ := accepted_iff.mp proof
    exact ⟨a,b,ts,ss,lex,parsed,checked_iff.mp done⟩

end JsProof.JSCert.Registered.ArraySetterVM
