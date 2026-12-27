import Test262ClassAccessorKeysLoop

/-!
The fresh prototype, constructor and method do not overwrite an existing
null-prototype object. Both suspension points preserve outer bindings.
The final binding is the constructor allocated before either yield.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassAccessorKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open ClassStatic (StateAfter)
open JsProof.Test262.Runtime (Lexeme)

variable {h : World} {s t : Stage} {name : String} {x y : Text} {d : Driver}
  {id : ObjectId} {o : Object} {shared : Bool} {kind : ClassStatic.Kind}

theorem Started.frame (made : Started name h s) : s.heap.extra = h.extra := by
  obtain ⟨_,_,built,rfl⟩ := made
  obtain ⟨_,seed,defined,_⟩ := ClassBuild.built built
  cases seed
  exact defined.effect.2.1

theorem distinct {h : World} (found : h.node id = some o) (a : Object) :
    id ≠ (h.allocate a).1 := by
  intro same
  rw [same,h.allocate_fresh] at found
  cases found

theorem Started.old_node (made : Started name h s) (found : h.node id = some o)
    (shared : Bool) : s.heap.node id = some o ∧ id ≠ s.holder shared := by
  obtain ⟨_,_,built,rfl⟩ := made
  obtain ⟨_,seed,defined,_⟩ := ClassBuild.built built
  cases seed
  let a := ClassBuild.proto ClassStatic.ordinaryParent
  let b := ClassBuild.fn ClassStatic.ordinaryParent name (h.allocate a).1
  have first := Heap.allocate_preserves found a
  have second := Heap.allocate_preserves first b
  exact ⟨(defined.effect.2.2 _ (distinct found a)).trans second,
    by cases shared; exact distinct found a;exact distinct first b⟩

theorem Generated.publication (ran : Generated d h x y t) :
    ∃ s u, Started (className d.declaration) h s ∧ Installed s d.getStatic .getter (literal x) u ∧
      s.heap.extra = h.extra ∧ u.heap.extra = h.extra ∧
      ObjectBox.lookup t.heap "C" = some (.object s.cls.ctor) := by
  obtain ⟨s,u,z,built,first,second,rfl⟩ := ran.both
  have same : z.cls = s.cls := by
    obtain ⟨_,_,_,_,_,get⟩ := first
    obtain ⟨_,_,_,_,_,set⟩ := second
    exact set.trans get
  refine ⟨_,_,built,first,built.frame,first.preserves.trans built.frame,?_⟩
  change some (.object z.cls.ctor : V) = _
  rw [same]

theorem false_key (h : World) :
    plain.toKey h (flag false) = some (.normal (key "false"),h) := rfl

theorem Installed.keeps_node (made : Installed s shared kind (flag false) t)
    (found : s.heap.node id = some o) (separate : id ≠ s.holder shared) :
    t.heap.node id = some o ∧ t.heap.extra = s.heap.extra := by
  obtain ⟨_,_,_,convert,defined,_⟩ := made
  rw [false_key] at convert
  cases convert
  refine ⟨?_,defined.pure⟩
  obtain ⟨_,_,step,_⟩ := defined
  exact (step.frame.2 id separate).trans (ClassStatic.preserved found _)

def Empty (h : World) (id : ObjectId) :=
  ObjectBox.lookup h "empty" = some (.object id) ∧ h.node id = some {prototype := none}

theorem initially_empty (h : World) : Empty (empty h) h.nodes.length :=
  ⟨rfl,h.node_allocate _⟩

theorem Empty.absent (before : Empty h id) (x : Text) :
    Membership h x (flag false) := by
  refine ⟨id,none,before.1,?_,rfl⟩
  cases size : h.nodes.length with
  | zero =>
    have lt := Heap.node_lt before.2
    rw [size] at lt
    exact False.elim (Nat.not_lt_zero _ lt)
  | succ n => exact .missing before.2 rfl rfl

theorem Single.empty (ran : Single h x shared kind t) (before : Empty h id) :
    Empty t.heap id ∧ ∃ s z, Started "C" h s ∧ Membership s.heap x (flag false) ∧
    Installed s shared kind (flag false) z ∧ t = z.publish := by
  obtain ⟨s,k,z,built,seen,install,rfl⟩ := ran
  obtain ⟨node,ne⟩ := built.old_node before.2 shared
  have obj : Empty s.heap id :=
    ⟨by unfold ObjectBox.lookup;rw [built.frame];exact before.1,node⟩
  have missed := obj.absent x
  have same := Option.some.inj ((member_iff.mpr seen).symm.trans (member_iff.mpr missed))
  subst k
  obtain ⟨saved,kept⟩ := install.keeps_node node ne
  have found : ObjectBox.lookup z.heap "empty" = some (.object id) := by
    unfold ObjectBox.lookup
    rw [kept]
    exact obj.1
  exact ⟨⟨found,saved⟩,_,_,built,missed,install,rfl⟩
theorem Loops.both {p : Program} {u : World} (run : Loops p h x y u) :
    ∃ s a z b, Started "C" (empty h) s ∧
      Installed s p.getter.shared .getter (flag false) a ∧
      Observed p a.publish true z ∧ Started "C" z b ∧
      ∃ c, Installed b p.setter .setter (flag false) c ∧ Assigned p c.publish u := by
  obtain ⟨g,z,t,first,read,second,write⟩ := run
  obtain ⟨same,s,a,made,_,get,rfl⟩ := first.empty (initially_empty h)
  have seen : Empty z h.nodes.length := by
    obtain ⟨_,_,_,rfl,_⟩ := read
    exact same
  obtain ⟨_,b,c,built,_,set,rfl⟩ := second.empty seen
  exact ⟨_,_,_,_,made,get,read,built,_,set,write⟩
end JsProof.Test262.ClassAccessorKeys
