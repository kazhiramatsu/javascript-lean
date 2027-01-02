import FlowBlockKeysCollect

/-!
The second traversal creates a fresh binding for each key. Resolve the
actual stored function, invoke the captured closure in the extended
memory, compare the values, and only then increment the index.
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

open Objects.Assign (indexKey)
open AnnexIteration (visits)
variable {f : Closure}

def call (m : Memory) (f : Closure) (expected : V) : Code Realm Unit :=
  (isolate m (LexicalMemory.invoke f)).bind fun pair =>
    require (pair.1 = .normal expected) (.done ())

theorem call_iff :
    Trace (call m f v) h () t ↔ f.invoke m = some (.normal v) ∧ h = t := by
  rw [call,bind_iff]
  constructor
  · rintro ⟨⟨result,cells⟩,u,ran,ok⟩
    obtain ⟨path,rfl⟩ := isolate_trace.mp ran
    change Trace (require (result = .normal v) (.done ())) h () t at ok
    rw [Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff] at ok
    obtain ⟨rfl,_,rfl⟩ := ok
    exact ⟨(LexicalMemory.invoke_iff.mp path).1,rfl⟩
  · rintro ⟨answer,rfl⟩
    exact ⟨(.normal v,m),h,isolate_trace.mpr ⟨LexicalMemory.invoke_iff.mpr ⟨answer,rfl⟩,rfl⟩,
      Flow.VM.execution_iff.mpr (require_iff.mpr ⟨rfl,Flow.Runs.done_iff.mpr ⟨rfl,rfl⟩⟩)⟩

def increment (n : Nat) := ObjectBox.plus (num n) (num 1) = some (num (n+1))

def compare (a n : Nat) (m : Memory) (k : Text) (i : ObjectId) (f : Closure) : Code Realm Unit :=
  (current m k).bind fun value =>
    (expect a (indexKey n) (.object i)).bind fun _ =>
      (call (m.bind false (text k)) f value).bind fun _ =>
        require (ObjectBox.plus (num n) (num 1) = some (num (n+1))) (.done ())

theorem compare_iff : Trace (compare a n m input i f) h () t ↔
    BlockKeys.read h a (indexKey n) = some (.object i) ∧
    f.invoke (m.bind false (text input)) = some (.normal (text input)) ∧
    increment n ∧ h = t := by
  rw [Trace,store_trace,compare,store_continue (current_eq ..),← store_trace,← Trace,then_iff]
  constructor
  · rintro ⟨_,access,rest⟩
    obtain ⟨read,rfl⟩ := expect_iff.mp access
    obtain ⟨_,invoked,last⟩ := then_iff.mp rest
    obtain ⟨answer,rfl⟩ := call_iff.mp invoked
    rw [Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff] at last
    exact ⟨read,answer,last.1,last.2.2⟩
  · rintro ⟨read,answer,inc,rfl⟩
    exact ⟨h,expect_iff.mpr ⟨read,rfl⟩,then_iff.mpr ⟨h,call_iff.mpr ⟨answer,rfl⟩,
      Flow.VM.execution_iff.mpr (require_iff.mpr ⟨inc,Flow.Runs.done_iff.mpr ⟨rfl,rfl⟩⟩)⟩⟩

abbrev Remaining := Memory × Nat × List Entry

def compareOne (h : Realm) (a : ObjectId) (k : Text) : Code Remaining Unit :=
  .read fun
    | (_,_,[]) => .blocked "no function left for this key"
    | (m,n,(i,f)::tail) => (isolate h (compare a n m k i f)).bind fun _ =>
        .write (m.bind false (text k),n+1,tail) (.done ())

theorem compareOne_iff {out} : Trace (compareOne h a input) (m,n,(i,f)::fs) () out ↔
    BlockKeys.read h a (indexKey n) = some (.object i) ∧
    f.invoke (m.bind false (text input)) = some (.normal (text input)) ∧
    increment n ∧ out = (m.bind false (text input),n+1,fs) := by
  rw [Trace,trace_iff,compareOne,effect,← trace_iff,← Trace,bind_iff]
  constructor
  · rintro ⟨⟨⟨⟩,t⟩,_,path,last⟩
    obtain ⟨read,answer,inc,_⟩ := compare_iff.mp (isolate_trace.mp path).1
    rw [Trace,trace_iff] at last; cases last
    exact ⟨read,answer,inc,rfl⟩
  · rintro ⟨read,answer,inc,rfl⟩
    exact ⟨((),h),_,isolate_trace.mpr
      ⟨compare_iff.mpr ⟨read,answer,inc,rfl⟩,rfl⟩,trace_iff.mpr rfl⟩

theorem compared_iff :
    (∃ active j, Trace (visits (compareOne h a) ks) (m,n,fs) () (active,j,[])) ↔
      BlockKeys.Compared a h ks fs n m := by
  induction ks generalizing m n fs with
  | nil =>
    constructor
    · rintro ⟨_,_,path⟩;cases (done_iff.mp path).2;exact .nil
    · intro ok;cases ok;exact ⟨_,_,done_iff.mpr ⟨rfl,rfl⟩⟩
  | cons k ks ih =>
    constructor
    · rintro ⟨_,_,path⟩
      rw [visits,then_iff] at path
      obtain ⟨_,head,rest⟩ := path
      cases fs with
      | nil => rw [Trace,trace_iff] at head;cases head
      | cons entry tail =>
        obtain ⟨i,f⟩ := entry
        obtain ⟨read,answer,inc,rfl⟩ := compareOne_iff.mp head
        exact .cons (BlockKeys.lookup_eq ..) read answer inc (ih.mp ⟨_,_,rest⟩)
    · intro ok
      cases ok with
      | cons _ read answer inc tail =>
        obtain ⟨_,_,path⟩ := ih.mpr tail
        exact ⟨_,_,then_iff.mpr ⟨_,compareOne_iff.mpr ⟨read,answer,inc,rfl⟩,path⟩⟩

end JsProof.Test262.BlockKeysComposition
