import Test262AnnexEscapeHooksObject

/-!
String conversion may allocate and fail. A failure returns the precise heap and exception from conversion. A normal return additionally requires the Annex B codec relation and both ECMAScript string bounds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEscapeHooks
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (key fn hidden num str V)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open AnnexEscape (Native Signature signature)
open Assignments (ascii)

abbrev Output := Outcome Journal Text

def Coerced (x : Input) (out : Output) :=
  Strings.Coerced (ops x) (initial x) x.receiver .string (ops x).codec.asText out

def finish (k : Native) : Objects.Completion Text → Option (Objects.Completion Text)
  | .typeError => some .typeError
  | .throwValue e => some (.throwValue e)
  | .normal s =>
    let t := k.apply s
    if Strings.allowed t then some (.normal t) else none

def invoke (k : Native) (x : Input) : Option Output := do
  let (c,h) ← Strings.toText (ops x) (initial x) x.receiver
  let d ← finish k c
  return (d,h)

inductive Invocation (k : Native) (x : Input) : Output → Prop where
  | symbolOrObject : Coerced x (.typeError,h) → Invocation k x (.typeError,h)
  | thrown : Coerced x (.throwValue e,h) → Invocation k x (.throwValue e,h)
  | value : Coerced x (.normal s,h) → AnnexEscape.Call k s t → Invocation k x (.normal t,h)

theorem invoke_iff : invoke k x = some out ↔ Invocation k x out := by
  constructor
  · intro ok
    obtain ⟨⟨c,h⟩,coerce,next⟩ := Assign.bind_some_iff.mp ok
    have first := Strings.coerce_iff.mp coerce
    cases c with
    | typeError => cases next; exact .symbolOrObject first
    | throwValue e => cases next; exact .thrown first
    | normal s =>
      have valid := Strings.representable coerce
      obtain ⟨d,ran,rest⟩ := Assign.bind_some_iff.mp next
      change (if Strings.allowed (k.apply s) then some (Objects.Completion.normal (k.apply s)) else none) = _ at ran
      split at ran
      next allowed =>
        cases ran
        cases rest
        exact .value first ⟨signature _,valid,AnnexEscape.converted valid,
          Native.iff.mp rfl,Strings.allowed_iff.mp allowed⟩
      next => contradiction
  · intro ok
    cases ok with
    | symbolOrObject first | thrown first =>
      unfold invoke
      rw [show Strings.toText (ops x) (initial x) x.receiver = _ from Strings.coerce_iff.mpr first]
      rfl
    | @value s h t first codec =>
      have allowed := Strings.allowed_iff.mpr codec.output
      have result := Native.iff.mpr codec.result
      unfold invoke
      rw [show Strings.toText (ops x) (initial x) x.receiver = _ from Strings.coerce_iff.mpr first]
      dsimp only [Bind.bind,Option.bind,finish]
      rw [result,allowed]
      rfl

theorem Invocation.deterministic (a : Invocation k x out) (b : Invocation k x other) :
    out = other := Option.some.inj ((invoke_iff.mpr a).symm.trans (invoke_iff.mpr b))

theorem exact_error (k : Native) :
    let h := ((record (initial .raises) .string).allocate (error [])).2
    Invocation k .raises (.throwValue (.object 8),h) ∧ h.node 8 = some (error []) ∧
    h.extra.calls = [.string] ∧
    Get deny h 8 (key "constructor") (.object 8) 2 (.normal (.object 2),h) :=
  ⟨invoke_iff.mp rfl,rfl,rfl,get_iff.mpr rfl⟩

theorem symbol_throws (k : Native) :
    Invocation k .symbol (.typeError,initial .symbol) := invoke_iff.mp rfl

theorem rejects_function (k : Native) (u v : Text) :
    let x := Input.exotic u v none
    let h := ((record (initial x) .exotic).allocate (fn 1 "" 0)).2
    Invocation k x (.typeError,h) ∧ h.node 8 = some (fn 1 "" 0) ∧ h.extra.calls = [.exotic] :=
  ⟨invoke_iff.mp rfl,rfl,rfl⟩

theorem exotic (k : Native) (u v : Text) (call : AnnexEscape.Call k s t) :
    let x := Input.exotic u v (some s)
    Invocation k x (.normal t,record (initial x) .exotic) := by
  intro x
  refine .value (s := s) ?_ call
  have done : (ops x).codec.asText (.primitive (.text s)) = some (.normal s) := by
    change (if Strings.allowed s then some (Objects.Completion.normal s) else none) = _
    exact ite_eq_left (Strings.allowed_iff.mpr call.input)
  exact .value (Conversion.Exotic.run_iff.mp rfl) done

def Order.calls : Order → List Hook
  | .string => [.string]
  | .skip => [.value]
  | .retry => [.string,.value]

def Order.log : Order → Text
  | .string => ascii "toString"
  | .skip => ascii "valueOf"
  | .retry => ascii "toStringvalueOf"

def Order.final (m : Order) : Store :=
  let h := initial (.order m)
  let h := if m = .retry then (h.allocate {prototype := some 0}).2 else h
  {h with extra := ⟨m.calls,m.log⟩}

theorem order (k : Native) (m : Order) :
    Invocation k (.order m) (.normal (ascii "undefined"),m.final) ∧
    m.final.extra.calls = m.calls ∧ m.final.extra.log = m.log := by
  refine ⟨invoke_iff.mp ?_,rfl,rfl⟩
  cases k <;> cases m <;> rfl

end JsProof.Test262.AnnexEscapeHooks
