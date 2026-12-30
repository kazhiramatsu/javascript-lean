import Test262SmClassBuiltinsTyped
import Test262SmClassBuiltinsRead

/-!
Both possible SharedArrayBuffer availability decisions are covered. The final conditional contributes exactly the two helper calls for one non-array intrinsic. The checker performs no repeated class construction during source replay.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBuiltins
open Objects
open GeneratorMeta (ascii V key flag num str)
open TypedArrays (Element)

def approved (p : Program) := eligible p && p.before.all (matchesArray p) &&
  p.after.all (matchesArray p)

structure Runs (p : Program) : Prop where
  earlier : Series p p.before
  loop : Typed p
  later : Series p p.after
  conditional : ∀ shared : Bool, Series p (if shared then [.shared] else [])

theorem Typed.enough {p} (ok : Typed p) : eligible p = true := by
  obtain ⟨_,_,_,visits,_⟩ := ok
  cases visits with
  | more _ _ _ _ rows _ =>
    exact (ran_iff.mp (rows (.typed .int8 .empty) (by simp only [column,List.mem_cons,true_or]))).1

theorem series_iff {p} (ok : eligible p = true) {xs} :
    Series p xs ↔ xs.all (matchesArray p) = true := by
  induction xs with
  | nil => exact ⟨fun _ => rfl,fun _ _ mem => nomatch mem⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true_iff]
    exact ⟨fun done => ⟨(ran_iff.mp (done x (.head _))).2,ih.mp (fun j h => done j (.tail _ h))⟩,
      fun ⟨test,tail⟩ j mem => (List.mem_cons.mp mem).elim
        (fun eq => eq.symm ▸ ran_iff.mpr ⟨ok,test⟩) (ih.mpr tail j)⟩

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true_iff,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨⟨good,xs⟩,ys⟩
    refine ⟨(series_iff good).mpr xs,visited good,(series_iff good).mpr ys,?_⟩
    intro shared
    apply (series_iff good).mpr
    cases shared <;> rfl
  · intro done
    have good := done.loop.enough
    exact ⟨⟨good,(series_iff good).mp done.earlier⟩,(series_iff good).mp done.later⟩

theorem many_columns {p} (ok : eligible p = true) (es : List Element) :
    Series p (es.flatMap column) := by
  induction es with
  | nil => exact fun _ mem => nomatch mem
  | cons e es ih =>
    intro j mem
    rw [List.flatMap_cons,List.mem_append] at mem
    exact mem.elim (one_column ok e j) (ih j)

theorem Runs.each {p} (done : Runs p) (shared : Bool) : Series p (allJobs p shared) := by
  intro j mem
  simp only [allJobs,List.mem_append] at mem
  rcases mem with ((first | middle) | after) | sab
  · exact done.earlier j first
  · exact many_columns done.loop.enough _ j middle
  · exact done.later j after
  · exact done.conditional shared j sab

theorem counts (p : Program) : checks p true = checks p false + (5+2*p.properties.repeats) := by
  simp only [checks,allJobs,Bool.false_eq_true,ite_false,ite_true,List.append_nil,List.map_append,
    List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  rfl

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmClassBuiltins
