import ObjectToDescriptor

/-! ECMA-262 (2025) §6.2.6.5. ToPropertyDescriptor observes six
names through the whole receiver chain. Other properties can vary
when the relevant lookups and any user calls preserve an explicit
simulation relation. Internal receiver and descriptor identities,
exceptions and side effects are preserved. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Properties.View
variable {A B : Type}

structure Matches (o p : Object) : Prop where
  parent : o.prototype = p.prototype
  own : ∀ f : Field, o.own f.key = p.own f.key

def Extends (h : Heap A) (t : Heap B) :=
  ∀ ⦃i o⦄, h.node i = some o → ∃ p, t.node i = some p ∧ Matches o p

theorem lookup (ok : Extends h t) {f : Field} (seen : Search h i f.key n hit) :
    Search t i f.key n hit := by
  generalize key : f.key = k at seen ⊢
  induction seen with
  | own node field =>
    obtain ⟨p,next,eq⟩ := ok node
    exact .own next (by rw [← key] at field ⊢;exact (eq.own f).symm.trans field)
  | missing node missing endOfChain =>
    obtain ⟨p,next,eq⟩ := ok node
    exact .missing next (by rw [← key] at missing ⊢;exact (eq.own f).symm.trans missing) (eq.parent.symm.trans endOfChain)
  | parent node missing ancestor _ ih =>
    obtain ⟨p,next,eq⟩ := ok node
    exact .parent next (by rw [← key] at missing ⊢;exact (eq.own f).symm.trans missing) (eq.parent.symm.trans ancestor) (ih key)

abbrev Rel (A B : Type) := Heap A → Heap B → Prop

structure Preserves (a : Hooks A) (b : Hooks B) (R : Rel A B) : Prop where
  nodes : ∀ ⦃h t⦄, R h t → Extends h t
  callable : ∀ ⦃h t⦄, R h t → ∀ i, a.callable h i = b.callable t i
  getter : ∀ ⦃h t⦄, R h t → ∀ id src,
    (a.call id (.object src) [] h).1 = (b.call id (.object src) [] t).1 ∧
    R (a.call id (.object src) [] h).2 (b.call id (.object src) [] t).2

variable {a : Hooks A} {b : Hooks B} {R : Rel A B} {h : Heap A} {t : Heap B}

theorem read (sim : Preserves a b R) (ok : R h t)
    (seen : Read a.call h (.object i) d (c,u)) :
    ∃ v, Read b.call t (.object i) d (c,v) ∧ R u v := by
  generalize pair : (c,u) = w at seen
  cases seen with
  | absent => cases pair;exact ⟨_,.absent,ok⟩
  | data => cases pair;exact ⟨_,.data,ok⟩
  | missing => cases pair;exact ⟨_,.missing,ok⟩
  | @getter g _ _ _ =>
    obtain ⟨same,post⟩ := sim.getter ok g i
    rw [← pair] at same post
    refine ⟨(b.call g (.object i) [] t).2,?_,post⟩
    have eq : c = (b.call g (.object i) [] t).1 := same
    rw [eq]
    exact .getter

theorem function (sim : Preserves a b R) (ok : R h t) (x : Value) :
    functionId (a.callable h) x = functionId (b.callable t) x := by
  cases x with
  | primitive p => cases p <;> rfl
  | symbol => rfl
  | object i => rw [functionId,functionId,sim.callable ok]

theorem fields (sim : Preserves a b R) (ok : R h t) (f : Field) (d : Fields) (x : Value) :
    f.fill (a.callable h) d x = f.fill (b.callable t) d x := by
  cases f with
  | getter | setter => rw [Field.fill,Field.fill,function sim ok]
  | _ => rfl

theorem consumed (sim : Preserves a b R) (ok : R h t) (f : Field)
    (d : Fields) (c : Completion Value) :
    ∃ result, consume a d f (c,h) = (result,h) ∧ consume b d f (c,t) = (result,t) := by
  cases c with
  | typeError | throwValue => exact ⟨_,rfl,rfl⟩
  | normal x =>
    rw [consume,consume,fields sim ok]
    split <;> exact ⟨_,rfl,rfl⟩

end JsProof.Objects.Properties.View
