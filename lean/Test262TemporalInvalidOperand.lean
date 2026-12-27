import Test262TemporalInvalidRealm

/-!
A named fixture is constructed once. An inline new-expression runs for
each comparison. The first conversion, if it is the initialized object,
copies its valid payload before the second string conversion starts.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalInvalid
open Objects Objects.Temporal
open GeneratorMeta (V key)
open TemporalConstruct (Input)

variable {S : Type} {w t : World S} {r : Realm} {s : Site}
  {b : Option Fixture} {i j : ObjectId} {f : Family}

def Ready (r : Realm) (w : World S) (f : Family) (i : ObjectId) : Prop :=
  ∃ v, w.internal i = some v ∧ v.family = f ∧ v.valid = true ∧
    w.heap.node i = some {prototype := some (r.prototype f)}

theorem Ready.preserved (ready : Ready r w f i) (pres : w.extendsHeap t) :
    Ready r t f i := by
  obtain ⟨v,slot,eq,valid,node⟩ := ready
  obtain ⟨node',kept⟩ := pres.2 _ _ node
  exact ⟨v,kept.trans slot,eq,valid,node'⟩

theorem Ready.branded (ready : Ready r w f i) : w.slots i f = true := by
  obtain ⟨v,slot,eq,_⟩ := ready
  rw [World.slots,slot]
  exact decide_eq_true eq

theorem Ready.method (ready : Ready r w s.family i) (pre : Live r s w)
    (member : s.op.proto = true) :
    ∀ call, Get call w.heap i (key s.op.name) (.object i) 2 (.normal (.object r.fn),w.heap) := by
  obtain ⟨_,_,_,_,node⟩ := ready
  have found := pre.method
  rw [holder,member] at found
  obtain ⟨_,base,own⟩ := found
  exact fun _ => ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.data⟩

def New (r : Realm) (w : World S) (x : Input) (i : ObjectId) (t : World S) :=
  TemporalBrand.Constructed r.toRealm w x i t

theorem new_value (r : Realm) (w : World S) {x : Input} (ok : appropriate f x = true) :
    ∃ i t, New r w x i t ∧ Ready r t f i ∧ w.extendsHeap t := by
  rw [appropriate,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨i,t,made,pres⟩ := TemporalBrand.constructed r.toRealm w (input := x) ok.2
  refine ⟨i,t,made,?_,pres⟩
  obtain ⟨v,_,valid,_,done⟩ := made
  have fam := valid.2.2.1.trans ok.1
  exact ⟨v,done.2.2.2.1,fam,done.1,by rw [← fam]; exact done.2.2.1⟩

inductive Setup (r : Realm) (w : World S) : Option Fixture → ObjectId → World S → Prop where
  | empty : Setup r w none 0 w
  | bind {entry : Fixture} {i t} : New r w entry.input i t → Setup r w (some entry) i t

def Shared (r : Realm) (w : World S) (s : Site) (b : Option Fixture) (i : ObjectId) : Prop :=
  initialized s.family b = true → Ready r w s.family i

theorem Shared.preserved (shared : Shared r w s b i) (pres : w.extendsHeap t) :
    Shared r t s b i := fun init => (shared init).preserved pres

theorem setup (r : Realm) (w : World S) (ok : prepared s b = true) :
    ∃ i t, Setup r w b i t ∧ Shared r t s b i ∧ w.extendsHeap t := by
  cases b with
  | none => exact ⟨_,_,.empty,(fun h => by cases h),World.unchanged _⟩
  | some entry =>
    obtain ⟨i,t,built,ready,pres⟩ := new_value r w (f := s.family) (x := entry.input) ok
    exact ⟨_,_,.bind built,fun _ => ready,pres⟩

inductive Evaluate (r : Realm) (w : World S) (bound : ObjectId) :
    Operand → ObjectId → World S → Prop where
  | ref : Evaluate r w bound .bound bound w
  | fresh {x j t} : New r w x j t → Evaluate r w bound (.fresh x) j t

theorem evaluate {x : Operand} (shared : Shared r w s b i) (ok : available s.family b x = true) :
    ∃ j t, Evaluate r w i x j t ∧ Ready r t s.family j ∧ w.extendsHeap t := by
  cases x with
  | bound => exact ⟨_,_,.ref,shared ok,World.unchanged _⟩
  | fresh input =>
    obtain ⟨_,_,made,ready,pres⟩ := new_value r w (f := s.family) (x := input) ok
    exact ⟨_,_,.fresh made,ready,pres⟩

inductive BeforeString (r : Realm) (w : World S) (i : ObjectId) : Bool → World S → Prop where
  | first : BeforeString r w i true w
  | second {v j t} : w.internal i = some v →
      w.create r.prototype v = some (j,t) → w.Created r.prototype v j t →
      BeforeString r w i false t

theorem before (first : Bool) (ready : Ready r w f i) :
    ∃ t, BeforeString r w i first t ∧ w.extendsHeap t := by
  cases first with
  | true => exact ⟨_,.first,World.unchanged _⟩
  | false =>
    obtain ⟨v,slot,_,valid,_⟩ := ready
    obtain ⟨j,t,run,done⟩ := World.created w r.prototype valid
    exact ⟨_,.second slot run done,done.2.2.2.2.2.2⟩

end JsProof.Test262.TemporalInvalid
