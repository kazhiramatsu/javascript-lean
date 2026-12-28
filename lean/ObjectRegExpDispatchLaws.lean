import ObjectRegExpDispatch

/-! Dispatch order and observability. A branded argument always
offers its internal source. An explicit override bypasses the flags
getter of a RegExp-like object, after its source getter has run. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpDispatch
open RegExpConstructor (Ops sourceKey)
open SpeciesConstructor (ctorKey)
variable {S : Type} {ops : Ops S} {slots : Slots} {i : ObjectId} {h t u : Heap S}

theorem match_error (bad : ops.strings.isRegExp h (.object i) = some (.throwValue err,t))
    (m : Mode) (f : Value) (slots : Slots) :
    Ran ops slots m h i f (.throwValue err,t) := .thrown bad

theorem identity (yes : ops.strings.isRegExp h (.object i) = some (.normal true,t))
    (same : Get ops.getter t i ctorKey (.object i) ops.fuel (.normal (.object ops.ctor),u))
    (slots : Slots) : Ran ops slots .call h i .undef (.normal (.reuse i),u) := by
  refine .normal yes ?_
  rw [Gated,ite_eq_left (And.intro rfl (And.intro rfl rfl))]
  refine .normal same ?_
  rw [Chosen,ite_eq_left rfl]

theorem ctor_error (yes : ops.strings.isRegExp h (.object i) = some (.normal true,t))
    (bad : Get ops.getter t i ctorKey (.object i) ops.fuel (.throwValue err,u))
    (slots : Slots) : Ran ops slots .call h i .undef (.throwValue err,u) := by
  refine .normal yes ?_
  rw [Gated,ite_eq_left (And.intro rfl (And.intro rfl rfl))]
  exact .thrown bad

theorem branded (source : ops.original i = some s) (flags : slots i = some fs)
    (rx : Bool) (h : Heap S) : Copied ops slots i rx .undef h
      (.normal (.prepare (text s) (text fs)),h) := by
  refine .normal (RegExpConstructor.branded source rx h) ?_
  rw [Finished,ite_eq_right (fun ne => ne rfl),source]
  exact ⟨fs,flags,rfl⟩

theorem clone (matchValue : ops.strings.isRegExp h (.object i) = some (.normal rx,t))
    (source : ops.original i = some s) (flags : slots i = some fs) :
    Ran ops slots .construct h i .undef (.normal (.prepare (text s) (text fs)),t) := by
  refine .normal matchValue ?_
  rw [Gated,ite_eq_right (fun eq => Mode.noConfusion eq.1)]
  exact branded source flags rx t

theorem override (matchValue : ops.strings.isRegExp h (.object i) = some (.normal rx,t))
    (source : ops.original i = some s) (given : f ≠ Value.undef) (slots : Slots) (m : Mode) :
    Ran ops slots m h i f (.normal (.prepare (text s) f),t) := by
  refine .normal matchValue ?_
  rw [Gated,ite_eq_right (fun eq => given eq.2.2)]
  refine .normal (RegExpConstructor.branded source rx t) ?_
  rw [Finished,ite_eq_left given]
  rfl

theorem source_error (yes : ops.strings.isRegExp h (.object i) = some (.normal true,t))
    (plain : ops.original i = none)
    (bad : Get ops.getter t i sourceKey (.object i) ops.fuel (.throwValue err,u))
    (f : Value) (slots : Slots) : Ran ops slots .construct h i f (.throwValue err,u) := by
  refine .normal yes ?_
  rw [Gated,ite_eq_right (fun eq => Mode.noConfusion eq.1)]
  refine .thrown ?_
  rw [RegExpConstructor.Selected,plain]
  exact bad

theorem explicit_flags (yes : ops.strings.isRegExp h (.object i) = some (.normal true,t))
    (plain : ops.original i = none)
    (source : Get ops.getter t i sourceKey (.object i) ops.fuel (.normal p,u))
    (given : f ≠ Value.undef) (slots : Slots) (m : Mode) :
    Ran ops slots m h i f (.normal (.prepare p f),u) := by
  refine .normal yes ?_
  rw [Gated,ite_eq_right (fun eq => given eq.2.2)]
  refine .normal (a := p) (t := u) ?_ ?_
  · rw [RegExpConstructor.Selected,plain]
    exact source
  · rw [Finished,ite_eq_left given]

theorem flags_error (yes : ops.strings.isRegExp h (.object i) = some (.normal true,t))
    (plain : ops.original i = none)
    (source : Get ops.getter t i sourceKey (.object i) ops.fuel (.normal p,u))
    (bad : Get ops.getter u i Strings.Protocol.flags (.object i) ops.fuel (.throwValue err,v))
    (slots : Slots) : Ran ops slots .construct h i .undef (.throwValue err,v) := by
  refine .normal yes ?_
  rw [Gated,ite_eq_right (fun eq => Mode.noConfusion eq.1)]
  refine .normal (a := p) (t := u) ?_ ?_
  · rw [RegExpConstructor.Selected,plain]
    exact source
  · rw [Finished,ite_eq_right (fun ne => ne rfl),plain]
    exact .thrown bad

end JsProof.Objects.RegExpDispatch
