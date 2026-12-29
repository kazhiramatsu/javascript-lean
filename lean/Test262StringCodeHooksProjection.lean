import Test262StringCodeHooksShift

/-! Resolve the saved var at the actual argument position. ToNumber
runs against the freshly allocated methods, after both property reads
on String and before lookup of charCodeAt on the resulting primitive. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringCodeHooks
open Objects
open StringSplitOrder (Methods ops)
open StringScripts (World)
open Values (Datum Text)

def inputs (name : String) : List StringCalls.Input := [.plain (.name name)]

def project (ms : Methods) (h : World) (name : String) (index : Nat)
    (want : Datum) : Option World := do
  let a ← StringCodes.select h .units
  let (vs,b) ← StringCalls.args (inputs name) a
  let (.text s,c) ← StringCodes.walk (ops ms) .units b [] vs | none
  let (d,t) ← (StringCodeUnits.link index).run (.primitive (.text s)) c
  if Harness.strict d want then some t else none

def Projected (ms : Methods) (h : World) (name : String) (index : Nat)
    (want : Datum) (t : World) :=
  ∃ a b vs s c d, StringCodes.Selected h .units a ∧
    StringCalls.Arguments (inputs name) a vs b ∧
    StringCodes.Walk (ops ms) .units b [] vs (.text s,c) ∧ Text.Representable s ∧
    StringCalls.Applied (StringCodeUnits.link index) (.primitive (.text s)) c d t ∧
    (!Harness.strict d want) = false

theorem projected (ok : project ms h name index want = some t) :
    Projected ms h name index want t := by
  obtain ⟨a,sel,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨vs,b⟩,args,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨r,c⟩,walk,rest⟩ := Assign.bind_some_iff.mp rest
  cases r with
  | text s =>
    obtain ⟨⟨d,u⟩,read,done⟩ := Assign.bind_some_iff.mp rest
    dsimp only at done
    split at done
    next yes =>
      cases done
      have converted := StringCodes.walk_iff.mp walk
      exact ⟨a,b,vs,s,c,d,StringCodes.selected sel,StringCalls.evaluated args,converted,
        converted.success,StringCalls.applied read,by rw [yes];rfl⟩
    next => cases done
  | _ => cases rest

end JsProof.Test262.StringCodeHooks
