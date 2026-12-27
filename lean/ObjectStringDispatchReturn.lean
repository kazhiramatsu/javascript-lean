import ObjectStringDispatchLaws

/-! A successful protocol dispatch with a present result proves that
GetMethod returned a callable value. It records the exact state used for
that read and that call. A method returning undefined is still present.
This inversion is independent of the implementation of the callbacks. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Protocol
variable {A S : Type} {ops : Ops S} {h t : Heap S} {a : Input} {v : Value}

theorem Then.success {src : Option (Outcome S A)}
    {next : A → Heap S → Result S → Prop}
    (ok : Then src next (.normal (some v),t)) :
    ∃ x u, src = some (.normal x,u) ∧ next x u (.normal (some v),t) := by
  cases ok with
  | normal read step => exact ⟨_,_,read,step⟩

theorem Executed.fetch {edition : Edition}
    (ok : Executed edition ops a h (.normal (some v),t)) :
    ∃ u, Fetched ops a u (.normal (some v),t) := by
  rw [Executed] at ok
  split at ok
  next => cases ok
  next =>
    split at ok
    next =>
      rw [Ready] at ok
      cases subject : a.pattern with
      | object i =>
        rw [subject] at ok
        dsimp only at ok
        split at ok
        next =>
          obtain ⟨_,_,_,guarded⟩ := Then.success ok
          rw [Guarded] at guarded
          split at guarded
          next =>
            obtain ⟨_,_,_,rendered⟩ := Then.success guarded
            rw [Rendered] at rendered
            split at rendered
            next => cases rendered
            next =>
              obtain ⟨_,_,_,inspected⟩ := Then.success rendered
              rw [Inspected] at inspected
              split at inspected
              next => exact ⟨_,inspected⟩
              next => cases inspected
          next => exact ⟨_,guarded⟩
        next => exact ⟨_,ok⟩
      | primitive _ | symbol _ =>
        rw [subject] at ok
        exact ⟨_,ok⟩
    next => cases ok

def Returned (ops : Ops S) (a : Input) (v : Value) (t : Heap S) :=
  ∃ before f u, getV ops before a = some (.normal f,u) ∧ nullish f = false ∧
    ops.strings.conversion.callable u f = true ∧
    ops.strings.conversion.call u f a.pattern a.actuals = some (.normal v,t)

theorem Executed.returned {edition : Edition}
    (ok : Executed edition ops a h (.normal (some v),t)) : Returned ops a v t := by
  obtain ⟨before,read⟩ := ok.fetch
  obtain ⟨f,u,got,applied⟩ := Then.success read
  have active := invoke_iff.mpr applied
  rw [invoke] at active
  split at active
  next => cases active
  next present =>
    split at active
    next yes =>
      obtain ⟨⟨out,final⟩,ran,done⟩ := Assign.map_some active
      cases out with
      | normal value =>
        cases done
        exact ⟨before,f,u,got,Bool.eq_false_iff.mpr present,yes,ran⟩
      | _ => cases done
    next => cases active

end JsProof.Objects.Strings.Protocol
