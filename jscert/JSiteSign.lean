import JSiteSign0
import JSiteSign1
import JSiteSign2
import JSiteSign3

namespace JsProof.JSCert.Typed.SiteModel
open Concrete Total
theorem checked {k ts s} (sig : Signature k ts s) : Checked k ts s := by
  cases sig with
  | group0 h => exact checked0 h
  | group1 h => exact checked1 h
  | group2 h => exact checked2 h
  | group3 h => exact checked3 h
  | group4 h => exact checked4 h
  | group5 h => exact checked5 h
  | group6 h => exact checked6 h
  | group7 h => exact checked7 h
  | group8 h => exact checked8 h
  | group9 h => exact checked9 h
  | group10 h => exact checked10 h
  | group11 h => exact checked11 h
  | group12 h => exact checked12 h
  | group13 h => exact checked13 h
  | group14 h => exact checked14 h
  | group15 h => exact checked15 h
  | group16 h => exact checked16 h
  | group17 h => exact checked17 h
  | group18 h => exact checked18 h
  | group19 h => exact checked19 h
  | group20 h => exact checked20 h
  | group21 h => exact checked21 h
  | group22 h => exact checked22 h
  | group23 h => exact checked23 h
  | group24 h => exact checked24 h
  | group25 h => exact checked25 h
  | group26 h => exact checked26 h
  | group27 h => exact checked27 h
  | group28 h => exact checked28 h
  | group29 h => exact checked29 h
  | group30 h => exact checked30 h
  | group31 h => exact checked31 h

end JsProof.JSCert.Typed.SiteModel
