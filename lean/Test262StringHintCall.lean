import Test262StringHintArguments

/-! Read the global String binding before evaluating its argument.
A direct conversion from an ordinary object must use the string
hint even when the general ToPrimitive default is numeric. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringHint
open Objects
open Objects.Strings
open StringScripts (World State getter)
open StringCoercion (Frame)
open Values (Text)

abbrev Evaluate := World → Option (Objects.Value × World)

def ordinary : Objects.Value → Bool
  | .symbol _ => false
  | _ => true

def applyString (r : Creation.Realm State) (h : World) (construct : Bool) (input : Evaluate) := do
  let (fn,t) ← StringMutation.read h 36 (PrimitiveHome.key "String")
  if fn = Objects.Value.object r.ctor then
    let (v,u) ← input t
    if ordinary v then Creation.run r u construct (.supplied v none) else none
  else none

def Applied (r : Creation.Realm State) (h : World) (construct : Bool)
    (input : Evaluate) (out : Outcome State Objects.Value) :=
  ∃ t v u converted, Get getter h 36 (PrimitiveHome.key "String") (.object 36) 3
    (.normal (.object r.ctor),t) ∧ input t = some (v,u) ∧
    (∀ i, v ≠ .symbol i) ∧ Coerced r.ops u v .string r.ops.codec.asText converted ∧
    Creation.Finished r construct converted out

theorem applied (ok : applyString r h construct input = some out) :
    Applied r h construct input out := by
  obtain ⟨⟨fn,t⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next good =>
    subst fn
    obtain ⟨⟨v,u⟩,evaluated,last⟩ := Assign.bind_some_iff.mp rest
    dsimp only at last
    split at last
    next supported =>
      obtain ⟨converted,conv,done⟩ := Creation.executed last
      refine ⟨t,v,u,converted,StringMutation.read_iff.mp read,evaluated,
        fun i eq => ?_,?_,done⟩
      · subst v;cases supported
      · cases conv with
        | symbol => cases supported
        | string _ coerced => exact coerced
    next => cases last
  next => cases rest

theorem Applied.run (result : Applied r h construct input out) :
    applyString r h construct input = some out := by
  obtain ⟨t,v,u,converted,read,evaluated,nonsymbol,conv,done⟩ := result
  have allowed : ordinary v = true := by
    cases v with
    | primitive | object => rfl
    | symbol i => exact False.elim (nonsymbol i rfl)
  refine Assign.bind_some_iff.mpr ⟨_,StringMutation.read_iff.mpr read,?_⟩
  dsimp only
  rw [ite_eq_left rfl]
  refine Assign.bind_some_iff.mpr ⟨_,evaluated,?_⟩
  dsimp only
  rw [ite_eq_left allowed]
  exact Creation.run_iff.mpr ⟨_,.string (.inr nonsymbol) conv,done⟩

theorem actual_hint (result : Applied r h mode input out) :
    ∃ v u intermediate, input h = some (v,u) ∧
      Conversion.Exotic.Converts r.ops.conversion r.ops.toPrimitive u (some .string)
        v intermediate := by
  obtain ⟨_,v,u,_,read,evaluated,_,conv,_⟩ := result
  cases StringMutation.get_state read
  cases conv with
  | typeError step | thrown step | value step _ => exact ⟨v,u,_,evaluated,step⟩

def invoke (f : Frame) (x : Argument) :=
  applyString (realm f) f.heap false (fun h => prepare h x)

theorem invoked (ok : invoke f x = some out) :
    ∃ v u intermediate, Prepared f.heap x v u ∧
      Conversion.Exotic.Converts (realm f).ops.conversion (realm f).ops.toPrimitive
        u (some .string) v intermediate ∧
      Applied (realm f) f.heap false (fun h => prepare h x) out := by
  obtain ⟨v,u,converted,eval,step⟩ := actual_hint (applied ok)
  exact ⟨v,u,converted,prepared eval,step,applied ok⟩

end JsProof.Test262.StringHint
