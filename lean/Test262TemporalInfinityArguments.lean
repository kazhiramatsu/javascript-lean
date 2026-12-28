import Test262TemporalInfinitySetup

/-!
The argument object is fresh. Its own fields come from the data
literal, followed by a single overriding definition. An overflow bag
is evaluated as an argument without consulting its data property.
In compare(other, bag), conversion of other precedes any bag reads.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalInfinity
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Live Ready)
open TemporalTypes (Part Bag Clean)
open GeneratorMeta (V key ascii)
open Values (Text Number)

variable {S : Type} {r : Realm} {w t : World S} {i : ObjectId} {k : Part} {xs : Bag}
  {v : V} {ks : List Part}
  {p : Program} {j : ObjectId} {sym : SymbolId} {u : World S} {sign : Sign}
  {a : Trial} {opt : Option Text} {strict : Bool}

def overflow (r : Realm) (x : Text) :=
  TemporalBrand.record r.toRealm "overflow" (.text x) none

inductive Supply (r : Realm) (w : World S) :
    Option Text → List V → World S → Prop where
  | absent : Supply r w none [] w
  | present (x : Text) : Supply r w (some x) [.object w.heap.nodes.length]
      (w.push (overflow r x) none)

def arguments (p : Program) (i b : ObjectId) (a : Trial) (more : List V) : List V :=
  if p.site.op = .compare then
    if a.second then [.object i,.object b] else [.object b,.object i]
  else .object b :: more

structure Argument (r : Realm) (p : Program) (j : ObjectId) (k : Part) (v : V)
    (w : World S) (opt : Option Text) (b : ObjectId) (more : List V) (t : World S) : Prop where
  spread : p.spread = true → ∀ key : Part, TemporalTypes.Seen w j key (TemporalTypes.lookup key p.values)
  fresh : w.heap.node b = none
  next : b = w.heap.nodes.length
  supply : Supply r (w.push (entry r p.values k v) none) opt more t
  holds : Holds r t b p.values k v

theorem argument (h : Context r sym p i j w) (k : Part) (v : V) (opt : Option Text) :
    ∃ b more t, Argument r p j k v w opt b more t ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,slot,e⟩ := World.push_state w (entry r p.values k v) none
  have held : Holds r _ _ p.values k v := ⟨node,slot⟩
  cases opt with
  | none => exact ⟨_,_,_,⟨h.read,fresh,rfl,.absent,held⟩,e⟩
  | some x =>
    have next := World.push_preserves (w.push (entry r p.values k v) none) (overflow r x) none
    exact ⟨_,_,_,⟨h.read,fresh,rfl,.present _,held.preserved next⟩,World.append e next⟩

def Prior (r : Realm) (p : Program) (i : ObjectId) (a : Trial) (w t : World S) :=
  (a.second = true → p.site.op = .compare) ∧
  (p.site.op = .compare → Ready r w p.site.family i) ∧
  TemporalInvalid.BeforeString r w i (!a.second) t

theorem prior (h : Context r sym p i j w) (ok : Checked p) (member : a ∈ trials p.site) :
    ∃ t, Prior r p i a w t ∧ w.extendsHeap t := by
  have bound : p.site.op = .compare → Ready r w p.site.family i := by
    intro compared
    apply h.shared
    apply ok.init
    rw [compared]
    intro bad
    cases bad
  have yes := trials_safe p.site a member
  cases b : a.second with
  | true =>
    obtain ⟨t,step,kept⟩ := TemporalInvalid.before false (bound (yes b))
    exact ⟨_,⟨yes,bound,by rw [b]; exact step⟩,kept⟩
  | false => exact ⟨_,⟨yes,bound,by rw [b]; exact .first⟩,World.unchanged _⟩

end JsProof.Test262.TemporalInfinity
