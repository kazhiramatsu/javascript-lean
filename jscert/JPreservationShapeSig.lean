import JPreservationShape

/-!
Mechanical elimination of every generated Sign family. Adding a new
signature able to produce a completion forces this list to be reviewed.
-/
namespace JsProof.JSCert.Typed.Invariant.Shape
open Concrete Total Window
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

private theorem excluded {P : Prop} (h : false = true) : P := Bool.noConfusion h

theorem selected {k ts t} (sig : Signature k ts t) (live : needed t = true) :
    Produces k ts t := by
  cases sig with
  | group0 s => cases s <;> first | exact excluded live | constructor
  | group1 s => cases s <;> first | exact excluded live | constructor
  | group2 s => cases s <;> first | exact excluded live | constructor
  | group3 s => cases s <;> first | exact excluded live | constructor
  | group4 s => cases s <;> first | exact excluded live | constructor
  | group5 s => cases s <;> first | exact excluded live | constructor
  | group6 s => cases s <;> first | exact excluded live | constructor
  | group7 s => cases s <;> first | exact excluded live | constructor
  | group8 s => cases s <;> first | exact excluded live | constructor
  | group9 s => cases s <;> first | exact excluded live | constructor
  | group10 s => cases s <;> first | exact excluded live | constructor
  | group11 s => cases s <;> first | exact excluded live | constructor
  | group12 s => cases s <;> first | exact excluded live | constructor
  | group13 s => cases s <;> first | exact excluded live | constructor
  | group14 s => cases s <;> first | exact excluded live | constructor
  | group15 s => cases s <;> first | exact excluded live | constructor
  | group16 s => cases s <;> first | exact excluded live | constructor
  | group17 s => cases s <;> first | exact excluded live | constructor
  | group18 s => cases s <;> first | exact excluded live | constructor
  | group19 s => cases s <;> first | exact excluded live | constructor
  | group20 s => cases s <;> first | exact excluded live | constructor
  | group21 s => cases s <;> first | exact excluded live | constructor
  | group22 s => cases s <;> first | exact excluded live | constructor
  | group23 s => cases s <;> first | exact excluded live | constructor
  | group24 s => cases s <;> first | exact excluded live | constructor
  | group25 s => cases s <;> first | exact excluded live | constructor
  | group26 s => cases s <;> first | exact excluded live | constructor
  | group27 s => cases s <;> first | exact excluded live | constructor
  | group28 s => cases s <;> first | exact excluded live | constructor
  | group29 s => cases s <;> first | exact excluded live | constructor
  | group30 s => cases s <;> first | exact excluded live | constructor
  | group31 s => cases s <;> first | exact excluded live | constructor

end JsProof.JSCert.Typed.Invariant.Shape
