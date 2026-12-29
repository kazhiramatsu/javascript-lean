import Test262StringCodes
import Test262StringCallScripts

/-! Projecting the produced string through its actual charCodeAt method.
The single-number round trip holds for every binary64 input. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

namespace JsProof.Test262.StringCodeUnits
open Objects
open Values (Datum Number Text)
open StringScripts (World)
open StringCodes (unit Call initial)

def link (index : Nat) : StringCalls.Link :=
  ⟨.position (.one .charCodeAt),
    [.plain (StringCalls.Parser.datum (.number (.ofNat index)))]⟩

def read (h : World) (c : Call) (index : Nat) : Option (Datum × World) := do
  let (.text s,t) ← StringCodes.invoke h c | none
  (link index).run (.primitive (.text s)) t

def Read (h : World) (c : Call) (index : Nat) (d : Datum) (u : World) :=
  ∃ s t, StringCodes.Invoked h c (.text s,t) ∧
    Text.Representable s ∧ StringCalls.Applied (link index) (.primitive (.text s)) t d u

theorem projected (ok : read h c i = some (d,u)) : Read h c i d u := by
  obtain ⟨⟨r,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases r with
  | text s =>
    have factory := StringCodes.invoked first
    exact ⟨s,t,factory,StringCodes.normal_valid factory,StringCalls.applied rest⟩
  | _ => cases rest

def numberCall (x : Number) : Call :=
  ⟨.units,[.plain (StringCalls.Parser.datum (.number x))]⟩

theorem single (x : Number) :
    StringCodes.invoke initial (numberCall x) = some (.text [unit x],initial) := by
  have valid : Text.Representable [unit x] :=
    ⟨Text.valid_singleton.mpr (StringCodes.unit_bound _),(by decide : 1 ≤ 9007199254740991)⟩
  change (if Strings.allowed [unit x] then some _ else none) = _
  rw [ite_eq_left (Strings.allowed_iff.mpr valid)]
  rfl

theorem read_unit {k : Nat} (bound : k < 65536) :
    (link 0).run (.primitive (.text [k])) initial = some (.number (.ofNat k),initial) := by
  have good : Text.Representable [k] :=
    ⟨Text.valid_singleton.mpr bound,(by decide : 1 ≤ 9007199254740991)⟩
  have literal : Strings.toText StringCalls.ops initial (.primitive (.text [k])) =
      some (.normal [k],initial) := by
    change (if Strings.allowed [k] then some (Objects.Completion.normal [k])
      else none).map (fun c => (c,initial)) = _
    rw [ite_eq_left (Strings.allowed_iff.mpr good)]
    rfl
  have execution : ((link 0).method.plan (.primitive (.text [k]))
      [.primitive (.number .posZero)]).run StringCalls.ops initial =
        some ⟨.normal (.number (.ofNat k)),initial,
          [.text (.primitive (.text [k])) (.normal [k]),
           .number (.primitive (.number .posZero)) (.normal .posZero)]⟩ := by
    change ((Strings.Position.one .charCodeAt).plan _ _).run _ _ = _
    simp only [Strings.Position.plan, Strings.nullish, Bool.false_eq_true, ↓reduceIte,
      Strings.Plan.run,Strings.Request.invoke,literal]
    rfl
  have found : StringCalls.lookup initial (.primitive (.text [k])) (link 0).method =
      some (.normal (link 0).method.value,initial) := rfl
  have inputs : StringCalls.args (link 0).arguments initial =
      some ([.primitive (.number .posZero)],initial) := rfl
  rw [StringCalls.Link.run,found]
  dsimp only [Bind.bind,Option.bind]
  rw [ite_eq_left rfl, inputs]
  dsimp only [Bind.bind,Option.bind]
  rw [execution]
  rfl

theorem roundtrip (x : Number) : Read initial (numberCall x) 0 (.number (.ofNat (unit x))) initial := by
  apply projected
  rw [read,single]
  exact read_unit (StringCodes.unit_bound x)

end JsProof.Test262.StringCodeUnits
