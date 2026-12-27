import Test262ClassGrammar

/-!
Derivations for every class in a Script, including those with no assertion.
The checks expose the complete-pair rule for private names and distinguish
an instance initializer from a static initializer.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Grammar
open Values Objects

theorem permitted_pair {xs a ys b zs}
    (ok : permitted (xs ++ a :: (ys ++ b :: zs)) = true) : a.compatible b = true := by
  induction xs with
  | nil =>
    rw [List.nil_append,permitted,Bool.and_eq_true,Bool.and_eq_true] at ok
    have all := ok.1.2
    rw [List.all_append,Bool.and_eq_true,List.all_cons,Bool.and_eq_true] at all
    exact all.2.1
  | cons e tail ih =>
    rw [List.cons_append,permitted,Bool.and_eq_true] at ok
    exact ih ok.2

theorem permitted_accessor {xs a ys b zs}
    (ok : permitted (xs ++ a :: (ys ++ b :: zs)) = true)
    (collision : a.sameName b = true) : a.pair b = true := by
  have yes := permitted_pair ok
  rw [Entry.compatible,collision] at yes
  exact yes

theorem permitted_static {xs a ys b zs}
    (ok : permitted (xs ++ a :: (ys ++ b :: zs)) = true)
    (collision : a.sameName b = true) : a.isStatic = b.isStatic := by
  have yes := permitted_accessor ok collision
  rw [Entry.pair,Bool.and_eq_true] at yes
  exact eq_of_beq yes.1

theorem permitted_named {xs e ys} (ok : permitted (xs ++ e::ys) = true) :
    e.permitted = true := by
  induction xs with
  | nil =>
    rw [List.nil_append,permitted,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ok.1.1
  | cons k tail ih =>
    rw [List.cons_append,permitted,Bool.and_eq_true] at ok
    exact ih ok.2

theorem distinct_named {xs d ys} (ok : distinct (xs ++ d::ys) = true) :
    d.valid = true ∧ ys.any (fun next => d.name == next.name) = false := by
  induction xs with
  | nil =>
    rw [List.nil_append,distinct,Bool.and_eq_true,Bool.and_eq_true] at ok
    refine ⟨ok.1.1,?_⟩
    cases hit : ys.any (fun next => d.name == next.name) with
    | false => rfl
    | true =>
      have no := ok.1.2
      rw [hit] at no
      cases no
  | cons k tail ih =>
    rw [List.cons_append,distinct,Bool.and_eq_true] at ok
    exact ih ok.2

theorem accessors (getter setter : ObjectId) :
    (descriptor none true getter >>= fun d => descriptor (some d) false setter) =
      some (.accessor (some getter) (some setter) false true) ∧
    (descriptor none false setter >>= fun d => descriptor (some d) true getter) =
      some (.accessor (some getter) (some setter) false true) := ⟨rfl,rfl⟩

theorem private_pair (getter setter : ObjectId) :
    combine (.getter getter) (.setter setter) = some (.accessor getter setter) ∧
    combine (.setter setter) (.getter getter) = some (.accessor getter setter) := ⟨rfl,rfl⟩

theorem pending_instance (l : Layout) (h : Store) (name : String) (hidden : Bool)
    (n : Option Nat) (regular : (Entry.mk name hidden false (.field n)).ctor = false) :
    let f := Field.mk name hidden (.value (.literal (literalValue n)))
    place l h ⟨name,hidden,false,.field n⟩ =
      some ({l with perInstance := {l.perInstance with fields := l.perInstance.fields ++ [f]}},h) := by
  rw [place,regular]
  rfl

theorem pending_static (l : Layout) (h : Store) (name : String) (hidden : Bool)
    (n : Option Nat) :
    let f := Field.mk name hidden (.value (.literal (literalValue n)))
    place l h ⟨name,hidden,true,.field n⟩ =
      some ({l with perClass := {l.perClass with fields := l.perClass.fields ++ [f]}},h) := by
  have ordinary : (Entry.mk name hidden true (.field n)).ctor = false := by
    rw [Entry.ctor]
    cases hidden <;> rfl
  rw [place,ordinary]
  rfl

theorem Loaded.at_class {h xs d ys final} (ok : Loaded h (xs ++ d::ys) final) :
    ∃ before after, Loaded h xs before ∧ Evaluated before d after ∧ Loaded after ys final := by
  induction xs generalizing h with
  | nil =>
    cases ok with
    | next eval tail => exact ⟨_,_,.done,eval,tail⟩
  | cons k xs ih =>
    rw [List.cons_append] at ok
    cases ok with
    | next first rest =>
      obtain ⟨before,after,pre,done,post⟩ := ih rest
      exact ⟨before,after,.next first pre,done,post⟩

theorem Program.Success.each {p : Program} {helper} (ok : p.Success helper)
    {xs d ys} (decls : p.classes = xs ++ d::ys) :
    d.valid = true ∧ ∃ before after ready,
      Loaded empty xs before ∧ Evaluated before d after ∧ d.Fresh before after ∧
      Loaded after ys ready ∧ d.Bound ready := by
  obtain ⟨valid,_,ready,_,_,history,all,_⟩ := ok
  rw [Program.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decls] at valid
  rw [decls] at history all
  obtain ⟨before,after,pre,done,post⟩ := history.at_class
  have final := all d (List.mem_append.mpr (.inr (.head _)))
  refine ⟨(distinct_named valid.1.1.2).1,before,after,ready,pre,done,?_,post,final⟩
  obtain ⟨_,_,_,_,_,_,_,_,fresh⟩ := done
  exact fresh
end JsProof.Test262.Classes.Grammar
