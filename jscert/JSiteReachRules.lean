import JSiteReach00
import JSiteReach02
import JSiteReach04
import JSiteReach06
import JSiteReach08
import JSiteReach10
import JSiteReach12
import JSiteReach14
import JSiteReach16
import JSiteReach18
import JSiteReach20
import JSiteReach22
import JSiteReach24
import JSiteReach26
import JSiteReach28
import JSiteReach30
import JSiteReach32
import JSiteReach34
import JSiteReach36
import JSiteReach38

namespace JsProof.JSCert.Typed.Reach
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferRule {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Applies cfg g xs) : Transfer base g xs := by
  cases step with
  | useFamily00 r => exact transferFamily00 base r
  | useFamily01 r => exact transferFamily01 base r
  | useFamily02 r => exact transferFamily02 base r
  | useFamily03 r => exact transferFamily03 base r
  | useFamily04 r => exact transferFamily04 base r
  | useFamily05 r => exact transferFamily05 base r
  | useFamily06 r => exact transferFamily06 base r
  | useFamily07 r => exact transferFamily07 base r
  | useFamily08 r => exact transferFamily08 base r
  | useFamily09 r => exact transferFamily09 base r
  | useFamily10 r => exact transferFamily10 base r
  | useFamily11 r => exact transferFamily11 base r
  | useFamily12 r => exact transferFamily12 base r
  | useFamily13 r => exact transferFamily13 base r
  | useFamily14 r => exact transferFamily14 base r
  | useFamily15 r => exact transferFamily15 base r
  | useFamily16 r => exact transferFamily16 base r
  | useFamily17 r => exact transferFamily17 base r
  | useFamily18 r => exact transferFamily18 base r
  | useFamily19 r => exact transferFamily19 base r
  | useFamily20 r => exact transferFamily20 base r
  | useFamily21 r => exact transferFamily21 base r
  | useFamily22 r => exact transferFamily22 base r
  | useFamily23 r => exact transferFamily23 base r
  | useFamily24 r => exact transferFamily24 base r
  | useFamily25 r => exact transferFamily25 base r
  | useFamily26 r => exact transferFamily26 base r
  | useFamily27 r => exact transferFamily27 base r
  | useFamily28 r => exact transferFamily28 base r
  | useFamily29 r => exact transferFamily29 base r
  | useFamily30 r => exact transferFamily30 base r
  | useFamily31 r => exact transferFamily31 base r
  | useFamily32 r => exact transferFamily32 base r
  | useFamily33 r => exact transferFamily33 base r
  | useFamily34 r => exact transferFamily34 base r
  | useFamily35 r => exact transferFamily35 base r
  | useFamily36 r => exact transferFamily36 base r
  | useFamily37 r => exact transferFamily37 base r
  | useFamily38 r => exact transferFamily38 base r
  | useFamily39 r => exact transferFamily39 base r

end JsProof.JSCert.Typed.Reach
