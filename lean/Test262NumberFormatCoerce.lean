import Test262NumberFormatHooks

/-!
Conversion is delayed until ThisNumberValue succeeds. When it runs,
the resulting heap is retained on both abrupt and normal outcomes.
Passing undefined has the same observable effect as omitting the
argument on the admitted intrinsics.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)

abbrev ConvertedValue := Except Fault Number

def scalar : V → Option ConvertedValue
  | .symbol _ | .primitive (.big _) => some (.error .typeError)
  | .primitive x => (Compound.number x).map Except.ok
  | _ => none

def conclusion : Objects.Completion V → Option ConvertedValue
  | .typeError => some (.error .typeError)
  | .throwValue e => if e = .object testError then some (.error .testError) else none
  | .normal v => scalar v

def coerce (h : World) (v : V) : Option (ConvertedValue × World) := do
  let (result,t) ← toPrimitive h v
  let number ← conclusion result
  return (number,t)

def Coerced (h : World) (v : V) (n : ConvertedValue) (t : World) :=
  ∃ result, Conversion.Exotic.Converts operations 11 h (some .number) v (result,t) ∧
    conclusion result = some n

def prepare (h : World) (x : Option Number) (v : V) : Option (Argument × World) := do
  if x = none ∨ v = .undef then return (.omitted,h)
  let (n,t) ← coerce h v
  return (.supplied (some n),t)

inductive Prepared (h : World) (x : Option Number) (v : V) : Argument → World → Prop where
  | skipped : x = none ∨ v = .undef → Prepared h x v .omitted h
  | needed : x ≠ none → v ≠ .undef → Coerced h v n t →
      Prepared h x v (.supplied (some n)) t

def call (h : World) (method : Method) (self param : V) : Option (Reply × World) := do
  let receiver := validReceiver h self
  let (arg,t) ← prepare h receiver param
  let result ← invoke method receiver arg
  return (result,t)

def Called (h : World) (method : Method) (self param : V) (out : Reply) (t : World) :=
  ∃ arg, Prepared h (validReceiver h self) param arg t ∧
    Executes method (validReceiver h self) arg out

variable {h t : World} {self param : V} {x : Option Number} {n : ConvertedValue}
  {arg : Argument} {method : Method} {out : Reply}

theorem coerce_iff : coerce h param = some (n,t) ↔ Coerced h param n t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,ran,ok⟩ := unpack ok
    obtain ⟨_,result,done⟩ := unpack ok
    cases done
    exact ⟨_,converts_iff.mp ran,result⟩
  · rintro ⟨_,ran,result⟩
    exact repack (converts_iff.mpr ran) (repack result rfl)

theorem prepare_iff : prepare h x param = some (arg,t) ↔ Prepared h x param arg t := by
  constructor
  · intro ok
    rw [prepare] at ok
    split at ok
    next skipped => cases ok;exact .skipped skipped
    next entered =>
      obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
      cases done
      exact .needed (fun eq => entered (.inl eq)) (fun eq => entered (.inr eq)) (coerce_iff.mp ran)
  · intro ok
    cases ok with
    | skipped skip => rw [prepare,ite_eq_left skip];rfl
    | needed rx px got =>
      have yes : ¬(x = none ∨ param = .undef) := fun h => h.elim rx px
      rw [prepare,ite_eq_right yes]
      exact repack (coerce_iff.mpr got) rfl

theorem called_iff : call h method self param = some (out,t) ↔ Called h method self param out t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,ready,ok⟩ := unpack ok
    obtain ⟨_,ran,done⟩ := unpack ok
    cases done
    exact ⟨_,prepare_iff.mp ready,invoke_iff.mp ran⟩
  · rintro ⟨_,ready,ran⟩
    exact repack (prepare_iff.mpr ready) (repack (invoke_iff.mpr ran) rfl)

theorem rejects_before_hook (invalid : validReceiver h self = none) (m : Method) (v : V) :
    call h m self v = some (.error .typeError,h) := by
  apply called_iff.mpr
  refine ⟨.omitted,.skipped (.inl invalid),?_⟩
  rw [invalid]
  exact .abrupt .receiver

theorem invoke_error {x : Number} {e : Fault} (recv : validReceiver h self = some x)
    (normal : method ≠ .toString) (given : param ≠ .undef)
    (raised : Coerced h param (.error e) t) :
    call h method self param = some (.error e,t) := by
  apply called_iff.mpr
  rw [Called,recv]
  exact ⟨_,.needed (by intro eq;cases eq) given raised,.abrupt (.abrupt normal)⟩
end JsProof.Test262.NumberFormat
