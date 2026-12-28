import Test262RegExpSeparatorObjectState

/-! Returning an object requires a second ordinary attempt, even
when that object has a @@split method. Throwing it propagates the
same identity immediately. Both paths retain the regexp allocation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 800000
namespace JsProof.Test262.RegExpSeparatorObject
open Objects
open Values (Number Text)
open Conversion (Attempts Ordinary toStringKey valueOfKey)
open RegExpNumberSplit (prepare prepared receiver)
open StringScripts (State)

def Valid (m : Method) := invoke m assigned = some (m.result fresh,after)

theorem valid (ok : (RegExpTextSeparator.make m.source assigned).isSome = true) : Valid m := by
  unfold RegExpTextSeparator.make at ok
  split at ok
  next good =>
    cases hit : RegExpInvalidControl.compile m.source.pattern with
    | none => rw [hit] at ok;cases ok
    | some p =>
      unfold Valid invoke
      rw [RegExpTextSeparator.make,ite_eq_left good,hit]
      rfl
  next => cases ok

theorem first (ok : Valid m) :
    Attempts (ops m).conversion assigned owner toStringKey
      (Outcome.map Conversion.candidate (m.result fresh,after)) := by
  apply Attempts.called (v := hook) (t := assigned) rfl rfl
  change call m assigned hook sep [] = _
  rw [call,ite_eq_left rfl,ite_eq_left ⟨rfl,rfl⟩]
  exact ok

theorem inherited (m : Method) :
    Attempts (ops m).conversion after owner valueOfKey (.normal none,after) := by
  exact Attempts.called (out := (.normal sep,after)) (v := .object 2) (t := after) rfl rfl rfl

def failure (m : Method) {α : Type} : Objects.Completion α :=
  if m.throws then .throwValue (.object fresh) else .typeError

theorem ordinary (ok : Valid m) :
    Ordinary (ops m).conversion assigned owner .string (failure m,after) := by
  have firstRead := first ok
  unfold Method.result at firstRead
  unfold failure
  cases hit : m.throws with
  | true =>
    rw [hit] at firstRead
    exact .thrown firstRead
  | false =>
    rw [hit] at firstRead
    exact .fallback (hint := .string) firstRead (inherited m)

theorem converted (ok : Valid m) :
    Strings.toText (ops m) assigned sep = some (failure m,after) := by
  have proof : Conversion.Exotic.FromObject (ops m).conversion (ops m).toPrimitive
      assigned owner (some .string) (failure m,after) :=
    .fallback (method := .undef) (t := assigned) rfl rfl (ordinary ok)
  have eq : Conversion.Exotic.run (ops m).conversion (ops m).toPrimitive assigned
      (some .string) sep = some (failure m,after) := proof.exec
  rw [Strings.toText,Strings.coerce,eq]
  unfold failure
  cases m.throws <;> rfl

def trace (m : Method) (n : Number) : Strings.Trace State :=
  ⟨failure m,after,[.text (receiver n) (.normal (NumberText.spelling n)),.text sep (failure m)]⟩

theorem split_error (ok : Valid m) (numeric : prepare l = some n) :
    Strings.SplitOrder.Executed RegExpSplit.uint (ops m) assigned (receiver n) sep .undef
      (trace m n) (failure m) := by
  have receive : Strings.toText (ops m) assigned (receiver n) =
      some (.normal (NumberText.spelling n),assigned) := (prepared numeric).text {} assigned
  apply Strings.SplitOrder.execute_iff.mp
  rw [Strings.SplitOrder.run,Strings.SplitOrder.plan,Strings.Plan.run,
    Strings.Request.invoke,receive]
  dsimp only [Strings.SplitOrder.middle]
  rw [ite_eq_left rfl,Strings.SplitOrder.last,Strings.Plan.run,Strings.Request.invoke,converted ok]
  unfold failure trace
  unfold failure
  cases m.throws <;> rfl

end JsProof.Test262.RegExpSeparatorObject
