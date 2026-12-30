import Test262TemporalParametersData

/-!
A dense array spread reads length before each indexed value and once
again for the done step. Repeated uses start at zero in the current
heap. A scalar const follows the same lexical initialization rules
without creating an array.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParameters
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)

variable {S : Type} {w u : World S} {e b : Env} {s : Seed} {i n a : Nat} {vs : List V}
  {g : Goal} {k : Key} {ks : List Key}

theorem collect (items : TemporalTypes.Available w a n i vs) :
    TemporalTypes.Walk (fun _ p q => p = q) a n w i vs w := by
  induction vs generalizing i with
  | nil =>
    have done : i = n := items.1
    rw [done]
    exact .done (items.2 _ (World.unchanged _)).1
  | cons x xs ih =>
    obtain ⟨len,get⟩ := items.2 _ (World.unchanged _)
    have lt : i < n := by
      have h : i + (xs.length+1) = n := items.1
      rw [← h,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    exact .more len lt (get 0 x rfl) rfl (ih (items.next (World.unchanged _)))

def Bound (e : Env) (k : Key) (v : V) :=
  TemporalDay.found e k = some ⟨some v,false⟩

theorem read {v : V} (g : Goal) (h : Bound e k v) : e.read g k = some v := by
  unfold Bound TemporalDay.found at h
  simp only [Env.read,h]

def Keeps (e b : Env) := ∀ k v, Bound e k v → Bound b k v

structure Init (g : Goal) (e : Env) (k : Key) (v : V) (b : Env) : Prop where
  uninitialized : e.read g k = none
  write : e.initialize k v = some b
  get : Bound b k v
  prior : Keeps e b
  target : b.target = e.target

theorem start (g : Goal) (p : Pending false e (k::ks)) (v : V) :
    ∃ b, Init g e k v b ∧ Pending false b ks := by
  have wait := p.waiting k List.mem_cons_self
  obtain ⟨sep,more⟩ := Bool.and_eq_true_iff.mp p.fresh
  have fresh : k ∉ ks := of_decide_eq_true sep
  let b := e.push k ⟨some v,false⟩
  refine ⟨b,⟨?_,?_,TopLevel.find_head _ _ _,?_,rfl⟩,more,?_⟩
  · unfold TemporalDay.found at wait
    simp only [Env.read,wait]
  · unfold TemporalDay.found at wait
    rw [Env.initialize,wait]; rfl
  · intro q j old
    have ne : k ≠ q := by
      intro eq
      subst q
      unfold Bound at old
      rw [wait] at old
      cases old
    exact (TopLevel.find_other _ ne _).trans old
  · intro q hj
    have ne : k ≠ q := fun eq => fresh (eq.symm ▸ hj)
    exact (TopLevel.find_other _ ne _).trans (p.waiting q (List.mem_cons_of_mem _ hj))

inductive Ready (e : Env) (w : World S) : Seed → Prop where
  | empty : Ready e w .empty
  | scalar {name x} : Bound e (key name) x.raw → Ready e w (.scalar name x)
  | array {name xs a} : Bound e (key name) (.object a) →
      TemporalTypes.Available w a (xs.map Atom.raw).length 0 (xs.map Atom.raw) →
      Ready e w (.array name xs)

theorem Ready.later (h : Ready e w s) (keep : Keeps e b) (ext : w.extendsHeap u) :
    Ready b u s := by
  cases h with
  | empty => exact .empty
  | scalar r => exact .scalar (keep _ _ r)
  | array r items => exact .array (keep _ _ r) (items.later ext)

inductive Use (g : Goal) (e : Env) (w : World S) : Seed → List V → Prop where
  | scalar {name} {x : Atom} : e.read g (key name) = some x.raw →
      Use g e w (.scalar name x) [x.raw]
  | spread {name} {xs : List Atom} {a} : e.read g (key name) = some (.object a) →
      TemporalTypes.Walk (fun _ p q => p = q) a (xs.map Atom.raw).length w 0 (xs.map Atom.raw) w →
      Use g e w (.array name xs) (xs.map Atom.raw)

def Evaluated (g : Goal) (e : Env) (w : World S) (s : Seed) (ts : Terms) :=
  if ts.useSeed then ∃ args, Use g e w s args ∧
    (ts.expand s).map Atom.raw = args ++ ts.rest.map Atom.raw
  else (ts.expand s).map Atom.raw = ts.rest.map Atom.raw

theorem mapped (xs ys : List Atom) :
    (xs ++ ys).map Atom.raw = xs.map Atom.raw ++ ys.map Atom.raw := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.raw :: (xs ++ ys).map Atom.raw = x.raw :: (xs.map Atom.raw ++ ys.map Atom.raw)
    rw [ih]

theorem eval (g : Goal) {ts : Terms} (h : Ready e w s) (valid : Legal s ts) :
    Evaluated g e w s ts := by
  obtain ⟨use,rest⟩ := ts
  cases use with
  | false => rfl
  | true =>
    refine ⟨s.values,?_,mapped s.items rest⟩
    cases h with
    | empty => exact (valid rfl rfl).elim
    | scalar r => exact .scalar (read g r)
    | array r items => exact .spread (read g r) (collect items)

end JsProof.Test262.TemporalParameters
