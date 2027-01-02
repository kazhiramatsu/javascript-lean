import JModelGeneratorGoalThrow

/-!
The accepted fragment produces a generator closure with stored source
and its own fresh prototype. The body remains deferred. The identity
of each new object and both descriptors are exposed to the client.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.DynamicGoal
open Test262 GeneratorGoal Flow.Linear AsyncMachine
open GeneratorMeta (Store World key generatorBase generatorCtor)
open Values (Text)

def allocate (s : GeneratorGoal.Source) : Code Store Deferred :=
  (emit fun h => h.allocate GeneratorMeta.prototypeObject).bind fun p =>
    (emit fun h => h.allocate (GeneratorMeta.generatorObject p "anonymous" {})).bind fun i =>
      .read fun t => .done ⟨s,p,i,t⟩

def delay (w : World) : Status → Code Store Deferred
  | .permitted ⟨⟨none,.empty⟩,⟨some x,.suspend⟩⟩ none =>
    insist (decide (w.data generatorCtor (key "prototype") = some (.object generatorBase)))
      (allocate ⟨⟨none,.empty⟩,⟨some x,.suspend⟩⟩)
  | _ => .blocked "unsupported deferred generator"

def defer (w : World) (xs : List Text) :=
  (decode true .generator xs).bind (delay w)

variable {w : World} {xs : List Text} {d : Deferred} {u : Store}

theorem delayed : Ends (defer w xs) w.heap d u ↔
    ∃ x, let s : GeneratorGoal.Source := ⟨⟨none,.empty⟩,⟨some x,.suspend⟩⟩
         compile true .generator xs = some (.permitted s none) ∧
         w.data generatorCtor (key "prototype") = some (.object generatorBase) ∧
         d = install w s ∧ u = d.heap := by
  rw [defer,AsyncMachine.bind]
  constructor
  · rintro ⟨result,mid,parsed,body⟩
    rw [relation,runs_iff,decoded] at parsed
    cases eq : compile true .generator xs with
    | none => rw [eq] at parsed; cases parsed
    | some status =>
      rw [eq] at parsed
      cases parsed
      unfold delay at body
      split at body
      · rename_i pattern x
        obtain ⟨link,run⟩ := checked.mp body
        have canonical : Ends (allocate ⟨⟨none,.empty⟩,⟨some x,.suspend⟩⟩)
            w.heap (install w ⟨⟨none,.empty⟩,⟨some x,.suspend⟩⟩)
            (install w ⟨⟨none,.empty⟩,⟨some x,.suspend⟩⟩).heap :=
          relation.mpr (runs_iff.mpr rfl)
        obtain ⟨same,post⟩ := unique run canonical
        exact ⟨x,rfl,of_decide_eq_true link,same,by rw [same]; exact post⟩
      · cases relation.mp body
  · rintro ⟨x,parsed,link,rfl,rfl⟩
    refine ⟨.permitted ⟨⟨none,.empty⟩,⟨some x,.suspend⟩⟩ none,w.heap,
      relation.mpr (runs_iff.mpr ?_),?_⟩
    · rw [decoded,parsed]; rfl
    · rw [delay]
      exact checked.mpr ⟨decide_eq_true link,relation.mpr (runs_iff.mpr rfl)⟩

theorem created_iff : (∃ f, Ends (defer w xs) w.heap f f.heap) ↔ Created w xs := by
  constructor
  · rintro ⟨_,body⟩
    obtain ⟨_,parsed,link,_⟩ := delayed.mp body
    exact created link (by rw [valid,parsed])
  · rintro ⟨⟨formals,body⟩,x,parsed,p,b,link,_⟩
    change formals = _ at p
    change body = _ at b
    subst formals body
    exact ⟨_,delayed.mpr ⟨x,parsed,link,rfl,rfl⟩⟩

end JsProof.JSCert.Registered.DynamicGoal
