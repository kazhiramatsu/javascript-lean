import Test262StringVisitMethods

/-! A newest-first record of assignments survives every completion.
Both normal and abrupt invocations place a true binding in front of
the old environment. Unwritten flags keep their original value. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringVisit
open Objects
open StringScripts (State World Binding)

def Written (h t : World) (updates : List String) :=
  t.extra.ticks = updates ++ h.extra.ticks ∧
  t.extra.locals = updates.map (fun s => binding s true) ++ h.extra.locals

def History (h t : World) := ∃ updates, Written h t updates

theorem unchanged (h : World) : History h h := ⟨[],rfl,rfl⟩

theorem compose (a : History h t) (b : History t u) : History h u := by
  obtain ⟨xs,ax,bx⟩ := a
  obtain ⟨ys,ay,by'⟩ := b
  refine ⟨ys ++ xs,?_,?_⟩
  · rw [ay,ax,List.append_assoc]
  · rw [by',bx,List.map_append,List.append_assoc]

def seen (name : String) : List String → Bool
  | [] => false
  | x :: xs => if x = name then true else seen name xs

theorem latest {locals : List Binding}
    (prior : locals.find? (fun b => b.name == name) = some (binding name value)) (updates : List String) :
    (updates.map (fun s => binding s true) ++ locals).find? (fun b => b.name == name) =
      some (binding name (seen name updates || value)) := by
  induction updates with
  | nil => exact prior
  | cons x xs ih =>
    rw [List.map_cons,List.cons_append,List.find?_cons,seen]
    by_cases same : x = name
    · subst x
      rw [ite_eq_left rfl]
      dsimp only [binding]
      rw [show (name == name) = true from decide_eq_true rfl]
      rfl
    · rw [ite_eq_right same]
      rw [show ((binding x true).name == name) = false from decide_eq_false same]
      exact ih

theorem observed {h t : World} (history : Written h t updates)
    (prior : h.extra.binding name = some (binding name b)) :
    t.extra.read name = some (.primitive (.flag (seen name updates || b))) := by
  have final : t.extra.binding name = some (binding name (seen name updates || b)) := by
    rw [State.binding,history.2]
    exact latest prior updates
  rw [State.read,final]
  rfl

theorem assigned {h : World} (ok : call ms i h f r args = some out) :
    ∃ c, find ms f = some c ∧ Written h out.2 [c.flag] := by
  obtain ⟨⟨flag,exit⟩,_,hit,_,_,_,rfl⟩ := call_iff.mp ok
  refine ⟨_,hit,?_⟩
  cases exit <;> exact ⟨rfl,rfl⟩

theorem read_only (ok : Get StringScripts.getter h i k v n out) : History h out.2 := by
  obtain ⟨_,_,read⟩ := ok
  generalize Option.map _ _ = d at read
  cases read <;> exact ⟨[],rfl,rfl⟩

theorem tracks (ms : Registry) (i : ObjectId) : Strings.Tracks (ops ms i) History := by
  refine ⟨⟨unchanged,compose,fun hit => read_only (StringScripts.lookup_iff.mp hit),?_⟩,?_⟩
  · intro h f r args out hit
    obtain ⟨c,_,done⟩ := assigned (ms:=ms) (i:=i) (args:=args) hit
    exact ⟨[c.flag],done⟩
  · intro h v out hit; cases hit

theorem retained (step : Strings.Executes (ops ms i) h plan out) : History h out.heap :=
  (tracks ms i).execution step

end JsProof.Test262.StringVisit
