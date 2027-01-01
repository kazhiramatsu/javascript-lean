import FlowClassEditEmbed

/-! Replace every primitive hook of the shared callback algorithm by
    an equivalent subprogram. The machines may use different request protocols. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.Callback.Replacement
variable {W Q P A B : Type} {left : System W Q Reply} {right : System W P Reply}

def Same (left : System W Q Reply) (right : System W P Reply)
    (x : Plan W Q Reply A) (y : Plan W P Reply A) : Prop :=
  ∀ s a t, Runs left x s a t ↔ Runs right y s a t

theorem Same.done (a : A) : Same left right (.done a) (.done a) :=
  fun _ _ _ => Runs.done_iff.trans Runs.done_iff.symm

theorem Same.blocked (reason : String) :
    Same left right (.blocked reason : Plan W Q Reply A) (.blocked reason) := by
  intro s a t
  constructor <;> intro ran <;> cases ran

theorem Same.read {x : W → Plan W Q Reply A} {y : W → Plan W P Reply A}
    (eq : ∀ s, Same left right (x s) (y s)) : Same left right (.read x) (.read y) :=
  fun s a t => Runs.read_iff.trans ((eq s s a t).trans Runs.read_iff.symm)

theorem Same.write {x : Plan W Q Reply A} {y : Plan W P Reply A} (s : W)
    (eq : Same left right x y) : Same left right (.write s x) (.write s y) :=
  fun _ a t => Runs.write_iff.trans ((eq s a t).trans Runs.write_iff.symm)

theorem Same.bind {x : Plan W Q Reply A} {y : Plan W P Reply A}
    {k : A → Plan W Q Reply B} {l : A → Plan W P Reply B}
    (eq : Same left right x y) (step : ∀ a, Same left right (k a) (l a)) :
    Same left right (x.bind k) (y.bind l) := by
  intro s b t
  rw [Runs.bind_iff,Runs.bind_iff]
  constructor
  · rintro ⟨a,u,h,r⟩
    exact ⟨a,u,(eq s a u).mp h,(step a u b t).mp r⟩
  · rintro ⟨a,u,h,r⟩
    exact ⟨a,u,(eq s a u).mpr h,(step a u b t).mpr r⟩

theorem Same.chain {x : Job W Q A} {y : Job W P A}
    {k : A → Job W Q B} {l : A → Job W P B}
    (eq : Same left right x y) (step : ∀ a, Same left right (k a) (l a)) :
    Same left right (Algorithm.bind x k) (Algorithm.bind y l) := by
  apply eq.bind
  intro a
  cases a with
  | ok value => exact step value
  | error reason => exact Same.done _

structure Hooks (left : System W Q Reply) (right : System W P Reply)
    (x : Effects W Q) (y : Effects W P) : Prop where
  box : ∀ v, Same left right (x.box v) (y.box v)
  get : ∀ i k, Same left right (x.get i k) (y.get i k)
  has : ∀ i k, Same left right (x.has i k) (y.has i k)
  convert : ∀ v, Same left right (x.convert v) (y.convert v)
  callable : ∀ v, Same left right (x.callable v) (y.callable v)
  invoke : ∀ c, Same left right (x.invoke c) (y.invoke c)
  allocate : ∀ i n, Same left right (x.allocate i n) (y.allocate i n)
  create : ∀ i k v, Same left right (x.create i k v) (y.create i k v)
  observe : ∀ q p k v, Same left right (x.observe q p k v) (y.observe q p k v)

end JsProof.Flow.Callback.Replacement
