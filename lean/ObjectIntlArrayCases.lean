import ObjectIntlArrayRange

/-!
Two ways of supplying consecutive failing options. Inline literals
allocate a different object each time, in written field order. Updates
perform [[Set]] on the same object after the previous exception is
caught. Slot 4 is reserved for the final dense literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Vector
open Values (Text)

def initial (xs : List Text) : Store := ⟨[{},prototype,{},{},own xs],()⟩

theorem allocated {xs : List Text} (ok : allowed xs = true) :
    Arrays.literal (some 1) ((xs.map Record.string).map some) = some (own xs) := by
  rw [Arrays.literal,List.length_map,ite_eq_left (fits ok)]
  rfl

def object (x : Getter) (v : Value) :=
  let first := ({prototype:=some 0} : Object).put x.name (.fresh v)
  if x.seed then first.put (field "type") (.fresh language) else first

section
variable {x : Getter} {h : Store} {xs : List Text} {v : Value} {o : Object}
  {choices : List String} {rest : List Value}

theorem data (ok : x.newEntry = true) (v : Value) : Data x (object x v) v := by
  unfold object
  cases seed : x.seed with
  | false =>
    have eq : x.before 0 = {prototype:=some 0} := by rw [Getter.before,seed]; rfl
    refine ⟨rfl,Object.own_put ..,fun k ne => ?_⟩
    rw [eq]
    exact Object.own_put_other _ ne _
  | true =>
    have distinct : x.name ≠ field "type" := by
      rw [Getter.newEntry,seed] at ok
      intro same
      rw [same] at ok
      cases ok
    have eq : x.before 0 = ({prototype:=some 0} : Object).put (field "type") (.fresh language) := by
      rw [Getter.before,seed]; rfl
    refine ⟨rfl,?_,fun k ne => ?_⟩
    · exact (Object.own_put_other _ distinct _).trans (Object.own_put ..)
    · rw [eq]
      by_cases yes : k = field "type"
      · rw [yes,Object.own_put]
        exact Object.own_put ..
      · rw [ite_eq_left rfl]
        rw [Object.own_put_other _ yes,Object.own_put_other _ ne,Object.own_put_other _ yes]

theorem Layout.alloc (l : Layout xs h) (o : Object) : Layout xs (h.allocate o).2 :=
  ⟨h.allocate_preserves l.quiet o,h.allocate_preserves l.parent o,h.allocate_preserves l.literal o⟩

theorem Layout.replace (l : Layout xs h) (o : Object) : Layout xs (h.setNode 5 o) :=
  ⟨(h.node_setNode_other (by decide) o).trans l.quiet,
    (h.node_setNode_other (by decide) o).trans l.parent,
    (h.node_setNode_other (by decide) o).trans l.literal⟩

end

inductive Fresh (x : Getter) : Store → List Value → Prop where
  | done : Fresh x h []
  | next : h.allocate (object x v) = (i,t) → h.node i = none →
      Throws x t i v → Fresh x t vs → Fresh x h (v::vs)

inductive Replaced (x : Getter) : Store → Value → List Value → Prop where
  | done : Replaced x h v []
  | next : h.node 5 = some o → Data x o v →
      (∀ call, Set call h 5 x.name next (.object 5) 1 (.normal true,t)) →
      Throws x t 5 next → Replaced x t next vs → Replaced x h v (next::vs)

variable {x : Getter} {h : Store} {xs : List Text} {v : Value} {o : Object}
  {choices : List String} {rest : List Value}

theorem fresh (domain : memberChoices .display x.name = some choices)
    (ok : admitted .display x = true) (layout : Layout xs h)
    (bad : rest.all (fails choices xs) = true) : Fresh x h rest := by
  induction rest generalizing h with
  | nil => exact .done
  | cons v vs ih =>
    rw [List.all_cons,Bool.and_eq_true] at bad
    let obj := object x v
    have good := layout.alloc obj
    have entry := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    exact .next rfl (h.allocate_fresh obj)
      (failed domain ok good (h.node_allocate obj) (data entry v) bad.1) (ih good bad.2)

theorem replaced (domain : memberChoices .display x.name = some choices)
    (ok : admitted .display x = true) (layout : Layout xs h) (bag : h.node 5 = some o)
    (d : Data x o v) (bad : rest.all (fails choices xs) = true) : Replaced x h v rest := by
  induction rest generalizing h o v with
  | nil => exact .done
  | cons next vs ih =>
    rw [List.all_cons,Bool.and_eq_true] at bad
    let new := o.put x.name (.fresh next)
    have ready := layout.replace new
    have placed := Heap.node_setNode bag new
    have now := (d.update bag next Coercion.reject).2
    exact .next bag d (fun call => (d.update bag next call).1)
      (failed domain ok ready placed now bad.1) (ih ready placed now bad.2)

end JsProof.Objects.Intl.Options.Vector
