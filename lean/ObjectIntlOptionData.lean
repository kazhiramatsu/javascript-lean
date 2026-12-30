import ObjectIntlGetterAttempt

/-!
ECMA-402 §9.2.11. Get and prior default processing precede conversion of
the selected data property. Updating that property uses ordinary [[Set]]
with the original options object as receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options
variable {S : Type} {h : Heap S} {x : Getter} {i : ObjectId} {v : Value}

structure Data (x : Getter) (o : Object) (v : Value) : Prop where
  parent : o.prototype = some 0
  target : o.own x.name = some (.fresh v)
  other : ∀ k, k ≠ x.name → o.own k = (x.before 0).own k

def Getter.literalBag (x : Getter) (v : Value) :=
  (x.before 0).put x.name (.fresh v)

theorem literal_data (x : Getter) (v : Value) : Data x (x.literalBag v) v := by
  refine ⟨?_,Object.own_put ..,fun k ne => Object.own_put_other _ ne _⟩
  unfold Getter.literalBag Getter.before
  split <;> rfl

theorem Data.update {o : Object} (d : Data x o v) (atBag : h.node i = some o)
    (new : Value) (call : Calls S) :
    Set call h i x.name new (.object i) 1
      (.normal true,h.setNode i (o.put x.name (.fresh new))) ∧
      Data x (o.put x.name (.fresh new)) new := by
  refine ⟨⟨some ⟨i,.fresh v⟩,.own atBag d.target,.data (.replace atBag d.target)⟩,
    d.parent,Object.own_put ..,?_⟩
  intro k ne
  exact (Object.own_put_other _ ne _).trans (d.other _ ne)

inductive ReadTo (s : Service) (call : Calls S) (h : Heap S) (i : ObjectId)
    (target : Key) (v : Value) : List Key → Prop where
  | here : Get call h i target (.object i) 2 (.normal v,h) →
      ReadTo s call h i target v (target::rest)
  | later : k ≠ target → Get call h i k (.object i) 2 (.normal (expected s k),h) →
      ReadTo s call h i target v rest → ReadTo s call h i target v (k::rest)

theorem Data.read {s ks} {o : Object} (d : Data x o v) (atBag : h.node i = some o)
    (absent : h.node 0 = some {}) (ok : x.reached s ks = true) (call : Calls S) :
    ReadTo s call h i x.name v ks := by
  induction ks with
  | nil => cases ok
  | cons k ks ih =>
    rw [Getter.reached] at ok
    split at ok
    next eq =>
      subst k
      exact .here ⟨some ⟨i,.fresh v⟩,.own atBag d.target,.data⟩
    next ne =>
      rw [Bool.and_eq_true] at ok
      refine .later ne ?_ (ih ok.2)
      rw [← of_decide_eq_true ok.1]
      rcases x.other 0 k with ⟨notHere,missing⟩ | slot
      · rw [missing]
        exact ⟨none,.parent atBag ((d.other _ ne).trans notHere) d.parent
          (.missing absent rfl rfl),.absent⟩
      · exact ⟨some ⟨i,.fresh (x.data k)⟩,.own atBag ((d.other _ ne).trans slot),.data⟩

variable {A : Type}
def select (s : Service) (call : Calls S) (i : ObjectId) (target : Key)
    (convert : Value → Heap S → Option (Outcome S A)) :
    List Key → Heap S → Option (Outcome S A)
  | [],_ => none
  | k::ks,h => do
    let out ← get call h i k (.object i) 2
    out.bind fun a t =>
      if k = target then convert a t
      else do
        guard (a = expected s k)
        select s call i target convert ks t

theorem ReadTo.select_eq {s call target ks} (r : ReadTo s call h i target v ks)
    (convert : Value → Heap S → Option (Outcome S A)) :
    select s call i target convert ks h = convert v h := by
  induction r with
  | here atKey =>
    rw [select,get_iff.mp atKey]
    dsimp only [Bind.bind,Option.bind,Outcome.bind]
    rw [ite_eq_left rfl]
  | later ne before _ ih =>
    rw [select,get_iff.mp before]
    dsimp only [Bind.bind,Option.bind,Outcome.bind]
    rw [ite_eq_right ne]
    simp only [guard]
    exact ih

end JsProof.Objects.Intl.Options
