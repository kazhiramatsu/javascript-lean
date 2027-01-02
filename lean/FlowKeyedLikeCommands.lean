import FlowKeyedLikeCall

/-!
Ordinary script statements keep the set-like instance available.
Assignments receive the heap produced by combination. Boolean assertions
inspect the actual primitive rather than applying truthiness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedLikeComposition
open Objects Flow.Linear KeyedLike
open GeneratorMeta (V key flag num repack unpack guarded)
open KeyedTable (Binding)
open KeyedCombine (Call)
open KeyedConstructorComposition (patch patch_eq fresh fresh_eq)
open KeyedConstruction (ask_store)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedLike.State} {a u : KeyedTable.State} {h : World}
  {i : ObjectId} {v : V} {arg : Instance} {r : Keyed.Record} {table : Keyed.Table}
  {c : Call} {fuel : Nat} {cmd : Cmd} {xs ys : List Cmd} {p : KeyedLike.Program}
  {strict helpers : Bool}


def command (fuel : Nat) : Cmd → Plan Unit
  | .shape b x sh => declare b x sh
  | .assign b x c => .read fun s =>
    insist (KeyedCombine.writable s.data b x) <|
    ask (combine fuel s c) fun (v,t) =>
      .write {s with data := KeyedTable.assign t b x v} (.done ())
  | .check c yes => .read fun s =>
    ask (combine fuel s c) fun (v,t) =>
      insist (decide (v = flag yes)) (.write {s with data := t} (.done ()))
  | .ordinary cmd => .read fun s =>
    ask (isolate s.data (KeyedCombineComposition.command fuel cmd)) fun (_,t) =>
      .write {s with data := t} (.done ())

theorem command_eq (cmd : Cmd) (s : KeyedLike.State) :
    store (command 132 cmd) s = run s cmd := by
  cases cmd with
  | shape => exact declare_eq ..
  | assign =>
    rw [command,store_read,store_test,run]
    apply continue_eq;intro _
    rw [ask_store,fixed_eq];rfl
  | check =>
    rw [command,store_read,ask_store,fixed_eq,run]
    apply continue_eq;rintro ⟨v,t⟩
    rw [store_test];rfl
  | ordinary cmd =>
    rw [command,store_read,ask_store,Query.run,store_effect,KeyedCombineComposition.command_eq,run]
    cases KeyedCombine.run s.data cmd <;> rfl

theorem command_sound (ran : Trace (command fuel cmd) s () t) : Step s t cmd := by
  cases cmd with
  | shape => exact declared.mp ran
  | assign =>
    rw [Trace,store_trace,command,store_read,store_test] at ran
    obtain ⟨_,allowed,ok⟩ := unpack ran
    rw [ask_store] at ok
    obtain ⟨⟨v,u⟩,got,last⟩ := unpack ok
    cases last;exact ⟨guarded allowed,_,_,combine_sound got,rfl⟩
  | check =>
    rw [Trace,store_trace,command,store_read,ask_store] at ran
    obtain ⟨⟨v,u⟩,got,ok⟩ := unpack ran
    rw [store_test] at ok
    obtain ⟨_,eq,last⟩ := unpack ok
    cases last;cases of_decide_eq_true (guarded eq)
    exact ⟨_,combine_sound got,rfl⟩
  | ordinary =>
    rw [Trace,store_trace,command,store_read,ask_store,Query.run] at ran
    obtain ⟨⟨⟨⟩,u⟩,got,last⟩ := unpack ran
    cases last;exact ⟨_,KeyedCombineComposition.command_sound (trace_iff.mpr got),rfl⟩

theorem command_complete (ok : Step s t cmd) :
    Enough fun f => Trace (command f cmd) s () t := by
  cases cmd with
  | shape => exact Enough.pure (declared.mpr ok)
  | assign =>
    obtain ⟨allowed,v,u,got,rfl⟩ := ok
    apply (combine_complete got).map
    intro n ran
    rw [Trace,store_trace,command,store_read,store_test]
    refine repack (x := ()) (by rw [allowed];rfl) ?_
    rw [ask_store,ran];rfl
  | check =>
    obtain ⟨u,got,rfl⟩ := ok
    apply (combine_complete got).map
    intro n ran
    rw [Trace,store_trace,command,store_read,ask_store]
    refine repack ran ?_
    rw [store_test]
    exact repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl
  | ordinary =>
    obtain ⟨u,got,rfl⟩ := ok
    apply (KeyedCombineComposition.command_complete got).map
    intro n ran
    rw [Trace,store_trace,command,store_read,ask_store,Query.run,trace_iff.mp ran];rfl

end JsProof.Test262.KeyedLikeComposition
