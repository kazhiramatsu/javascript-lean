import Test262IteratorPowerModel

/-! The observation factors through the indexed iterator, helper
and push algorithms. The source identity is fixed by the loop
record and reused by each explicit next call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorPower
open Objects Iteration
open Objects.Compound.Power (Engine)
open GeneratorMeta (V key guarded)
open IteratorMapped (Read)
open IteratorTrace (Memory data)
open IteratorPlan (static_get)

def Started (e : Engine) (p : Input) (l : Loop) (h : Memory) :=
  ∃ t u z, IteratorMapped.Prepared IteratorMapped.initial (.plain p.values) l.base t ∧
    IteratorMapped.Literal t [] l.items u ∧
    IteratorConsumer.Began (context e p l.base) .map u l.base.source
      (.object IteratorInputs.callback) l.iter z ∧
    Read z l.iter IteratorStream.iteratorKey (.object IteratorStream.identityFn) ∧
    Flattened (drive (hooks e p l.base) l.iter) z Symbols.Constant.iterator.id
      (.object l.iter) (.normal l.record,h)

theorem started {e p l h} (ok : start e p = some (l,h)) : Started e p l h := by
  unfold start at ok
  obtain ⟨⟨b,t⟩,prep,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨items,u⟩,lit,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨iter,z⟩,mapped,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,got,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨finish,out⟩,taken,eq⟩ := Assign.bind_some_iff.mp rest
  cases finish with
  | normal recd =>
    cases eq
    exact ⟨t,u,z,IteratorMapped.prepared prep,IteratorMapped.allocated lit,
      IteratorConsumer.began mapped,static_get (of_decide_eq_true (guarded got)),
      flattenable_iff.mp taken⟩
  | _ => cases eq

def Stepped (e : Engine) (p : Input) (l : Loop) (h : Memory) (move : Move) (t : Memory) :=
  Moved (drive (hooks e p l.base) l.iter) true l.record h (move,t) ∧ (data t).invalid = false

theorem stepped {e p l h move t} (ok : step e p l h = some (move,t)) :
    Stepped e p l h move t := by
  unfold step at ok
  obtain ⟨⟨_,_⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,valid,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨Iteration.step_iff.mp ran,IteratorTrace.false_of_guard valid⟩

def Paired (e : Engine) (p : Input) (l : Loop) (h z : Memory) :=
  ∃ v t c j w u nextValue,
    Stepped e p l h (.item v) t ∧ Read t l.base.source (key "next") (.object IteratorStream.arrayNext) ∧
    IteratorMapped.load l.base.source t = some c ∧
    Indexed.Step (Indexed.plain IteratorPass.layout) ⟨t,c⟩ (j,w) ∧ u = IteratorMapped.store l.base.source w ∧
    Read u j IteratorResult.valueKey nextValue ∧ IteratorMapped.Pushed u l.items [v,nextValue] z

theorem paired {e p l h z} (ok : pair e p l h = some z) : Paired e p l h z := by
  unfold pair at ok
  obtain ⟨⟨move,t⟩,progress,rest⟩ := Assign.bind_some_iff.mp ok
  cases move with
  | item first =>
    obtain ⟨_,method,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨ans,u⟩,next,rest⟩ := Assign.bind_some_iff.mp rest
    cases ans with
    | normal obj =>
      cases obj with
      | object index =>
        obtain ⟨_,push,rest⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨v,read,ran⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨c,j,w,source,did,ans,_⟩ := IteratorMapped.advanced next
        cases ans
        exact ⟨first,t,c,_,w,_,v,stepped progress,static_get (of_decide_eq_true (guarded method)),
          source,did,rfl,static_get read,static_get (of_decide_eq_true (guarded push)),Append.plan ran⟩
      | _ => cases rest
    | _ => cases rest
  | _ => cases rest

def Entries (h : Memory) (i : ObjectId) (vs : List V) :=
  ∃ a b c d, Read h i (Assign.indexKey 0) a ∧ Read h i (Assign.indexKey 1) b ∧
    Read h i (Assign.indexKey 2) c ∧ Read h i (Assign.indexKey 3) d ∧ vs = [a,b,c,d]

theorem collected {h i vs} (ok : entries h i = some vs) : Entries h i vs := by
  unfold entries at ok
  obtain ⟨a,one,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,two,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨c,three,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨d,four,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨a,b,c,d,static_get one,static_get two,static_get three,static_get four,rfl⟩

def Executed (e : Engine) (p : Input) (vs : List V) :=
  ∃ l h t u z, Started e p l h ∧ Paired e p l h t ∧ Paired e p l t u ∧
    Stepped e p l u .exhausted z ∧ Entries z l.items vs

theorem executed (e : Engine) (p : Input) : Executed e p (output e p) := by
  have ok : observe e p = some (output e p) := by rw [progression]
  unfold observe at ok
  obtain ⟨⟨l,h⟩,initial,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,one,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,two,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨move,z⟩,last,rest⟩ := Assign.bind_some_iff.mp rest
  cases move with
  | exhausted => exact ⟨l,h,t,u,z,started initial,paired one,paired two,stepped last,collected rest⟩
  | _ => cases rest

end JsProof.Test262.IteratorPower
