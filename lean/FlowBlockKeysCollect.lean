import FlowBlockKeysPush

/-!
An emitted key gets a fresh lexical binding. Load the binding before
passing its value to push. The output realm, new lexical history and
next index are all available at each prefix of the walk.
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
abbrev Collection := Realm × Memory × Nat

def current {S : Type} (m : Memory) (k : Text) : Code S V :=
  (isolate (m.bind false (text k)) (LexicalMemory.load (m.fresh [] false))).bind fun
    | (.normal value,_) => .done value
    | _ => .blocked "expected the initialized iteration binding"

theorem current_eq {S : Type} (m k) (s : S) :
    effect (current m k) s = some (text k,s) := by
  rw [current,sequence,isolate_eq,LexicalMemory.load_eq]
  rw [show ForOf.Lexical.load (m.bind false (text k)) (m.fresh [] false) =
    some (.normal (text k)) from BlockKeys.lookup_eq m k]
  rfl

def collectOne (a : ObjectId) (k : Text) : Code Collection Unit :=
  .read fun ⟨h,m,n⟩ =>
    (current m k).bind fun value => (isolate h (push a n value)).bind fun result =>
      .write (result.2,m.bind false (text k),n+1) (.done ())

theorem collectOne_iff {out} : Trace (collectOne a input) (h,m,n) () out ↔
    ∃ t u, BlockKeys.Pushed h a n (text input) t u ∧
      out = (u,m.bind false (text input),n+1) := by
  rw [Trace,store_trace,collectOne,store_read,store_continue (current_eq ..),store_bind,
    isolate_eq,store_effect]
  constructor
  · intro ok
    cases st : store (push a n (text input)) h with
    | none => rw [st] at ok;cases ok
    | some u =>
      rw [st] at ok;cases ok
      obtain ⟨t,w⟩ := push_iff.mp (store_trace.mpr st)
      exact ⟨t,u,w,rfl⟩
  · rintro ⟨t,u,call,rfl⟩
    rw [store_trace.mp (push_iff.mpr ⟨t,call⟩)]
    rfl

theorem gather_iff :
    (∃ endMem endIndex, Trace (visits (collectOne a) ks) (h,m,n) () (u,endMem,endIndex)) ↔
      BlockKeys.Appended a ks n m h u := by
  induction ks generalizing h n m with
  | nil =>
    constructor
    · rintro ⟨_,_,hit⟩
      obtain ⟨_,eq⟩ := done_iff.mp hit
      cases eq; exact .nil
    · intro w;cases w;exact ⟨_,_,done_iff.mpr ⟨rfl,rfl⟩⟩
  | cons k ks ih =>
    constructor
    · rintro ⟨cells,index,path⟩
      rw [visits,then_iff] at path
      obtain ⟨_,first,tail⟩ := path
      obtain ⟨_,_,pushed,rfl⟩ := collectOne_iff.mp first
      exact .cons (BlockKeys.lookup_eq ..) pushed (ih.mp ⟨cells,index,tail⟩)
    · intro w
      cases w with
      | cons _ call rest =>
        obtain ⟨_,_,tail⟩ := ih.mpr rest
        exact ⟨_,_,then_iff.mpr ⟨_,collectOne_iff.mpr ⟨_,_,call,rfl⟩,tail⟩⟩

def contents (a : Nat) : Nat → List Text → Code Realm Unit
  | _,[] => .done ()
  | n,k :: ks => (expect a (indexKey n) (text k)).bind fun _ => contents a (n+1) ks

theorem contents_iff : Trace (contents a n ks) h () t ↔ BlockKeys.Stored h a n ks ∧ h = t := by
  induction ks generalizing n with
  | nil =>
    constructor
    · exact fun w => ⟨.nil,(done_iff.mp w).2⟩
    · exact fun w => done_iff.mpr ⟨rfl,w.2⟩
  | cons k ks ih =>
    rw [contents,then_iff]
    constructor
    · rintro ⟨_,head,rest⟩
      obtain ⟨read,rfl⟩ := expect_iff.mp head
      obtain ⟨tail,rfl⟩ := ih.mp rest
      exact ⟨.cons read tail,rfl⟩
    · rintro ⟨w,rfl⟩
      cases w with
      | cons head tail => exact ⟨_,expect_iff.mpr ⟨head,rfl⟩,ih.mpr ⟨tail,rfl⟩⟩

end JsProof.Test262.BlockKeysComposition
