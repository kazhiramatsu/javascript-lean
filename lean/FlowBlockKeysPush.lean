import FlowBlockKeysAccess

/-!
Resolve push on the actual array before evaluating its argument.
A closure argument allocates the ordinary prototype and function in
the realm returned by the lookup. Each call checks its new length and
uses the original budget for the element and length edits.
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

def expectNormal (op : Code Realm (Objects.Completion V)) (v : V) : Code Realm Unit :=
  op.bind fun
    | .normal answer => require (answer = v) (.done ())
    | _ => .blocked "unexpected abrupt completion"

theorem expectNormal_iff {op} :
    Trace (expectNormal op v) h () t ↔ Trace op h (.normal v) t := by
  rw [expectNormal,bind_iff]
  constructor
  · rintro ⟨out,m,path,ok⟩
    cases out <;> try (rw [Trace,trace_iff] at ok;cases ok;done)
    next result =>
      change Trace (require (result = v) (.done ())) m () t at ok
      rw [Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff] at ok
      obtain ⟨rfl,_,rfl⟩ := ok
      exact path
  · exact fun path => ⟨.normal v,t,path,Flow.VM.execution_iff.mpr
      (require_iff.mpr ⟨rfl,Flow.Runs.done_iff.mpr ⟨rfl,rfl⟩⟩)⟩

def resolve (a : Nat) :=
  expectNormal (SearchEffects.HookFlow.load a (EditScripts.key method))
    (.object (EditScripts.slot method))

theorem resolve_iff : Trace (resolve a) h () t ↔
    SearchEffects.ops.get h a (EditScripts.key method) =
      some (.normal (.object (EditScripts.slot method)),t) := by
  rw [resolve,expectNormal_iff,Trace,trace_iff,SearchEffects.HookFlow.load_effect];rfl

def invokePush (a n : Nat) (v : V) :=
  expectNormal (Flow.EditSchedule.invoke EditScripts.EditFlow.methods (request a v) 2)
    (num (n+1))

theorem invokePush_iff : Trace (invokePush a n v) t () u ↔
    ∃ work, Objects.ArrayUpdate.Executes EditScripts.ops t (request a v)
      (.normal (num (n+1)),u) work ∧ work ≤ 2 :=
  expectNormal_iff.trans (Flow.EditSchedule.invoked EditScripts.EditFlow.models)

def push (a n : Nat) (v : V) : Code Realm Unit :=
  (resolve a).bind fun _ => invokePush a n v

theorem push_iff : Trace (push a n v) h () u ↔ ∃ t, BlockKeys.Pushed h a n v t u := by
  rw [push,then_iff]
  apply exists_congr;intro t
  rw [resolve_iff,invokePush_iff]
  exact ⟨fun ⟨r,w⟩ => ⟨r,w⟩, fun hit => ⟨hit.found,hit.steps⟩⟩

def allocate (obj : Objects.Object) : Code Realm ObjectId :=
  .read fun h => .write (h.allocate obj).2 (.done (h.allocate obj).1)

def closure : Code Realm ObjectId :=
  .read fun h =>
    (allocate (FunctionNew.ordinaryPrototype (h.nodes.length+1))).bind fun proto =>
      allocate (FunctionNew.ordinaryFunction "" 0 proto)

theorem closure_iff : Trace closure h i t ↔
    i = (FunctionNew.ordinary h "" 0).1 ∧ t = (FunctionNew.ordinary h "" 0).2 := by
  rw [Trace,trace_iff]
  change some (FunctionNew.ordinary h "" 0) = some (i,t) ↔ _
  rw [Option.some.injEq]
  exact ⟨fun hit => by rw [hit];exact ⟨rfl,rfl⟩,fun ⟨id,heap⟩ => by rw [id,heap]⟩

def capturePush (a n : Nat) : Code Realm ObjectId :=
  (resolve a).bind fun _ => closure.bind fun i =>
    (invokePush a n (.object i)).bind fun _ => .done i

theorem capturePush_iff : Trace (capturePush a n) h i u ↔
    ∃ t, BlockKeys.Captured h a n i u t := by
  rw [capturePush,then_iff]
  apply exists_congr; intro t
  rw [resolve_iff,bind_iff]
  constructor
  · rintro ⟨get,j,s,fresh,rest⟩
    obtain ⟨w,pushed,tail⟩ := then_iff.mp rest
    obtain ⟨rfl,rfl⟩ := done_iff.mp tail
    obtain ⟨id,rfl⟩ := closure_iff.mp fresh
    exact ⟨get,id,invokePush_iff.mp pushed⟩
  · rintro ⟨get,id,steps⟩
    exact ⟨get,i,_,closure_iff.mpr ⟨id,rfl⟩,
      then_iff.mpr ⟨u,invokePush_iff.mpr steps,done_iff.mpr ⟨rfl,rfl⟩⟩⟩

end JsProof.Test262.BlockKeysComposition
