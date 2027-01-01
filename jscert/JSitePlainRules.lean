import JSitePlain00
import JSitePlain02
import JSitePlain04
import JSitePlain06
import JSitePlain08
import JSitePlain10
import JSitePlain12
import JSitePlain14
import JSitePlain16
import JSitePlain18
import JSitePlain20
import JSitePlain22
import JSitePlain24
import JSitePlain26
import JSitePlain28
import JSitePlain30
import JSitePlain32
import JSitePlain34
import JSitePlain36
import JSitePlain38

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferRule {cfg : Input} {g : Judgment} {xs : List Judgment}
    (table : Tables cfg) (step : Execution.Applies cfg g xs) : Transfer g xs := by
  cases step with
  | useFamily00 r => exact transferFamily00 table r
  | useFamily01 r => exact transferFamily01 table r
  | useFamily02 r => exact transferFamily02 table r
  | useFamily03 r => exact transferFamily03 table r
  | useFamily04 r => exact transferFamily04 table r
  | useFamily05 r => exact transferFamily05 table r
  | useFamily06 r => exact transferFamily06 table r
  | useFamily07 r => exact transferFamily07 table r
  | useFamily08 r => exact transferFamily08 table r
  | useFamily09 r => exact transferFamily09 table r
  | useFamily10 r => exact transferFamily10 table r
  | useFamily11 r => exact transferFamily11 table r
  | useFamily12 r => exact transferFamily12 table r
  | useFamily13 r => exact transferFamily13 table r
  | useFamily14 r => exact transferFamily14 table r
  | useFamily15 r => exact transferFamily15 table r
  | useFamily16 r => exact transferFamily16 table r
  | useFamily17 r => exact transferFamily17 table r
  | useFamily18 r => exact transferFamily18 table r
  | useFamily19 r => exact transferFamily19 table r
  | useFamily20 r => exact transferFamily20 table r
  | useFamily21 r => exact transferFamily21 table r
  | useFamily22 r => exact transferFamily22 table r
  | useFamily23 r => exact transferFamily23 table r
  | useFamily24 r => exact transferFamily24 table r
  | useFamily25 r => exact transferFamily25 table r
  | useFamily26 r => exact transferFamily26 table r
  | useFamily27 r => exact transferFamily27 table r
  | useFamily28 r => exact transferFamily28 table r
  | useFamily29 r => exact transferFamily29 table r
  | useFamily30 r => exact transferFamily30 table r
  | useFamily31 r => exact transferFamily31 table r
  | useFamily32 r => exact transferFamily32 table r
  | useFamily33 r => exact transferFamily33 table r
  | useFamily34 r => exact transferFamily34 table r
  | useFamily35 r => exact transferFamily35 table r
  | useFamily36 r => exact transferFamily36 table r
  | useFamily37 r => exact transferFamily37 table r
  | useFamily38 r => exact transferFamily38 table r
  | useFamily39 r => exact transferFamily39 table r

end JsProof.JSCert.Typed.NoSymbols
