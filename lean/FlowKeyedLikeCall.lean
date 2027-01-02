import FlowKeyedLikeActions

/-!
Resolve the receiver and actual argument, run the selected Set
algorithm, and materialize its result on the post-acquisition heap.
The local iterator state does not escape into the outer script.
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


def combine (fuel : Nat) (s : KeyedLike.State) (c : Call) : Query.Op (V × KeyedTable.State) :=
  fetch s.arg fun arg =>
  (KeyedCombineComposition.operands s.data c).bind fun (i,j) =>
  insist (decide (j = arg.self)) <|
  (capture arg s.data i).bind fun (xs,r,h) =>
  (isolate .fresh (KeyedSet.loop (actions h arg xs) c.op fuel (.start r.size))).bind fun (answer,_) =>
  isolate {s.data with heap := h} (KeyedCombineComposition.publish answer)

theorem combine_eq (fuel : Nat) (s : KeyedLike.State) (c : Call) :
    Query.eval (combine fuel s c) = (do
      let arg ← s.arg
      let (i,j) ← KeyedCombine.resolve s.data c
      guard (decide (j = arg.self))
      let (xs,r,h) ← KeyedLike.lookup arg s.data i
      let (answer,_) ← Keyed.Combine.run (KeyedLike.hooks h arg xs) c.op fuel .fresh (.start r.size)
      return KeyedCombine.make {s.data with heap := h} answer) := by
  rw [combine,Query.lookup]
  apply continue_eq;intro arg
  rw [Query.bind,KeyedCombineComposition.operands_eq]
  apply continue_eq;rintro ⟨i,j⟩
  rw [Query.test];apply continue_eq;intro _
  rw [Query.bind,capture_eq];apply continue_eq;rintro ⟨xs,r,h⟩
  rw [Query.bind,Query.run,KeyedSet.loop_eq (hooks h arg xs)]
  apply continue_eq;rintro ⟨answer,_⟩
  rw [Query.run,KeyedCombineComposition.publish_eq];rfl

theorem fixed_eq (s : KeyedLike.State) (c : Call) :
    Query.eval (combine 132 s c) = KeyedLike.combine s c := combine_eq ..

theorem combine_iff :
    Query.eval (combine fuel s c) = some (v,u) ↔
    ∃ arg i xs r h answer last, s.arg = some arg ∧
      KeyedCombine.Resolved s.data c i arg.self ∧ Captured arg s.data i xs r h ∧
      Trace (KeyedSet.loop (actions h arg xs) c.op fuel (.start r.size)) .fresh answer last ∧
      KeyedCombine.make {s.data with heap := h} answer = (v,u) := by
  rw [combine_eq]
  constructor
  · intro ok
    obtain ⟨arg,found,ok⟩ := unpack ok
    obtain ⟨⟨i,j⟩,got,ok⟩ := unpack ok
    obtain ⟨_,eq,tail⟩ := unpack ok
    have same : j = arg.self := of_decide_eq_true (guarded eq)
    subst j
    obtain ⟨⟨xs,r,h⟩,made,rest⟩ := unpack tail
    obtain ⟨⟨answer,last⟩,ran,done⟩ := unpack rest
    exact ⟨_,_,_,_,_,_,_,found,KeyedCombine.resolve_iff.mp got,KeyedLike.lookup_iff.mp made,
      (KeyedSet.loop_iff (hooks h arg xs)).mpr ran,Option.some.inj done⟩
  · rintro ⟨arg,i,xs,r,h,answer,last,found,got,made,ran,done⟩
    refine repack found (repack (KeyedCombine.resolve_iff.mpr got) ?_)
    refine repack (x := ()) (by rw [decide_eq_true rfl];rfl) ?_
    exact repack (KeyedLike.lookup_iff.mpr made)
      (repack ((KeyedSet.loop_iff (hooks h arg xs)).mp ran) (congrArg some done))

theorem combine_sound (ok : Query.eval (combine fuel s c) = some (v,u)) : Combined s c v u := by
  obtain ⟨arg,i,xs,r,h,answer,last,found,got,made,ran,done⟩ := combine_iff.mp ok
  exact ⟨_,_,_,_,_,_,_,found,got,made,KeyedSet.sound (hooks h arg xs) ran,done⟩

theorem combine_complete (ok : Combined s c v u) :
    Enough fun n => Query.eval (combine n s c) = some (v,u) := by
  obtain ⟨arg,i,xs,r,h,answer,last,found,got,made,ran,done⟩ := ok
  exact (KeyedSet.complete (hooks h arg xs) ran).map fun _ body =>
    combine_iff.mpr ⟨_,_,_,_,_,_,_,found,got,made,body,done⟩

end JsProof.Test262.KeyedLikeComposition
