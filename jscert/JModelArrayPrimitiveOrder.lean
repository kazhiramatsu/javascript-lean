import JModelArrayPrimitiveProgram

/-!
Recover the first and optional second method call from a conversion.
An exception in the first call skips both the second lookup and the
array operation. An object return causes the second lookup to start
after the allocation. The argument to that second call is still the
original receiver.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayPrimitiveVM
open Objects
open Test262 ArrayPrimitive
open Test262.GeneratorMeta (V)
open ArrayLengthVM (Run run_iff)
open Values (Text Datum)
open Conversion (Hint Attempts)
variable {m : Methods} {h t : Memory} {e : V} {d : Datum} {hint : Hint}
  {out : Answer}

def Tried (m : Methods) (h : Memory) (k : Key) (result : Outcome EventLog (Option V)) :=
  Run (Flow.Coercion.attempt (hooks m) objectId k) h result

theorem tried_iff {k : Key} {result : Outcome EventLog (Option V)} :
    Tried m h k result ↔ Attempts (conversion m) h objectId k result := by
  rw [Tried,run_iff,Flow.Linear.effect_of_implements
    (Flow.Coercion.attempt_iff (models m) objectId k)]
  exact Conversion.attempt_iff

theorem first_or_second (sel : selected m hint out) :
    (∃ a, Tried m (initial m) hint.first a ∧
      (∀ u, a ≠ (.normal none,u)) ∧ out = Conversion.finish a) ∨
    (∃ middle b, Tried m (initial m) hint.first (.normal none,middle) ∧
      Tried m middle hint.second b ∧ out = Conversion.finish b) := by
  cases (no_exotic m hint out).mp sel with
  | typeError tried | thrown tried | immediate tried =>
    exact .inl ⟨_,tried_iff.mpr tried,(by intro _ impossible; cases impossible),rfl⟩
  | fallback first next => exact .inr ⟨_,_,tried_iff.mpr first,tried_iff.mpr next,rfl⟩

theorem fail_key (bad : Tried m (initial m) Conversion.toStringKey (.throwValue e,t)) :
    Run (step m .readKey) (initial m) (.throwValue e,t) ∧
    ∀ d, Run (step m (.assignKey d)) (initial m) (.throwValue e,t) := by
  have key := preferred_string (tried_iff.mp bad)
  exact ⟨step_iff.mpr (show Fetched m _ from .thrown key),
    fun d => step_iff.mpr (show Put m (.primitive d) _ from .thrown key)⟩

theorem fail_length (bad : Tried m (initial m) Conversion.valueOfKey (.throwValue e,t)) :
    Run (step m .assignLength) (initial m) (.throwValue e,t) :=
  step_iff.mpr (assign_iff.mp (failed_call (preferred_number (tried_iff.mp bad))))

def failing (a b : Text) : Methods := ⟨some (.fail a),some (.fail b)⟩

theorem independent (a b : Text) (d : Datum) :
    let m := failing a b
    let h := initial m
    Run (step m .readKey) h (.throwValue (.primitive (.text b)),record .string h) ∧
    Run (step m (.assignKey d)) h (.throwValue (.primitive (.text b)),record .string h) ∧
    Run (step m .assignLength) h (.throwValue (.primitive (.text a)),record .number h) := by
  let m := failing a b
  have key : Tried m (initial m) Conversion.toStringKey
      (.throwValue (.primitive (.text b)),record .string (initial m)) :=
    tried_iff.mpr (.called (v:=.object stringFn) (t:=initial m)
      (out:=(.throwValue (.primitive (.text b)),record .string (initial m))) rfl rfl rfl)
  have size : Tried m (initial m) Conversion.valueOfKey
      (.throwValue (.primitive (.text a)),record .number (initial m)) :=
    tried_iff.mpr (.called (v:=.object valueFn) (t:=initial m)
      (out:=(.throwValue (.primitive (.text a)),record .number (initial m))) rfl rfl rfl)
  exact ⟨(fail_key key).1,(fail_key key).2 d,fail_length size⟩

theorem second_receiver (a : Text) :
    let m : Methods := ⟨some .object,some (.fail a)⟩
    let h := initial m
    ∃ i u, h.node i = none ∧ u.node i = some empty ∧ u.extra = [Call.number] ∧
      Tried m h Conversion.valueOfKey (.normal none,u) ∧
      Tried m u Conversion.toStringKey (.throwValue (.primitive (.text a)),record .string u) ∧
      Run (step m .assignLength) h (.throwValue (.primitive (.text a)),record .string u) := by
  let m : Methods := ⟨some .object,some (.fail a)⟩
  let h := initial m
  let z := record .number h
  let u := (z.allocate empty).2
  have first : Attempts (conversion m) h objectId Conversion.valueOfKey (.normal none,u) :=
    .called (v:=.object valueFn) (t:=h) (out:=(.normal (.object z.nodes.length),u)) rfl rfl rfl
  have second : Attempts (conversion m) u objectId Conversion.toStringKey
      (.throwValue (.primitive (.text a)),record .string u) :=
    .called (v:=.object stringFn) (t:=u)
      (out:=(.throwValue (.primitive (.text a)),record .string u)) rfl rfl rfl
  have sel : selected m .number (.throwValue (.primitive (.text a)),record .string u) :=
    (no_exotic m .number _).mpr (.fallback (second := (.throwValue (.primitive (.text a)),record .string u)) first second)
  exact ⟨z.nodes.length,u,z.allocate_fresh empty,z.node_allocate empty,rfl,
    tried_iff.mpr first,tried_iff.mpr second,
    step_iff.mpr (assign_iff.mp (failed_call (.thrown sel)))⟩

end JsProof.JSCert.Registered.ArrayPrimitiveVM
