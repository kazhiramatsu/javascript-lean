import JPreservationShapeResult
import JPreservationCompose

/-!
ES5 statement lists in JsPrettyRules.v 133–154 and JsInterpreter.v
1874–1884. The last non-empty value survives a later empty completion.
This also applies to the payload of break and continue. A thrown value
is necessarily non-empty.
-/
namespace JsProof.JSCert.Typed.Invariant.Sequence
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

def block (xs : List T) := T.node "stat_block" [ls xs]
def fill (v r : T) := if r.atN 1 == emptyRV then r.replaceAt 1 v else r
def Abrupt (r : T) := (r.atN 0).tag ≠ "restype_normal"
def Saved (s v : T) := v = emptyRV ∨ Value s v

variable {s t u v r x c : T}

theorem Saved.normal (h : Saved s v) : Normal s v := by
  rcases h with rfl | hv
  · exact .empty
  · exact .value hv

theorem Saved.later (h : Saved s v) (f : Later s t) : Saved t v :=
  h.imp_right (fun value => value.later f)

theorem Saved.stable (h : Saved s v) : asVal v = v := by
  rcases h with rfl | hv
  · rfl
  · exact Value_asVal hv

theorem filled (prior : Saved s v) (kind : String) (label : T) :
    fill v (result kind emptyRV label) = result kind v label := by
  have same := (T.beq_iff emptyRV emptyRV).mpr rfl
  unfold fill
  change (if emptyRV == emptyRV then T.node "res" [atom ("restype_" ++ kind),v,label]
    else result kind emptyRV label) = T.node "res" [atom ("restype_" ++ kind),asVal v,label]
  rw [same,prior.stable]
  rfl

theorem unchanged (hv : Value s x) (v : T) (kind : String) (label : T) :
    fill v (result kind x label) = result kind x label := by
  unfold fill
  split
  · next eq =>
    have h : asVal x = emptyRV := (T.beq_iff _ _).mp eq
    rw [Value_asVal hv] at h
    obtain ⟨_,rfl⟩ := hv.raw
    cases h
  · rfl

theorem preserve (old : Saved s v) (latest : Result s r) : Result s (fill v r) := by
  cases latest with
  | normal h =>
    unfold fill
    split
    · next =>
      have eq := old.stable
      have post := Result.normal old.normal
      unfold result at post
      rw [eq] at post
      exact post
    · exact .normal h
  | raised hv =>
    rw [unchanged hv]
    exact .raised hv
  | returned hv =>
    rw [unchanged hv]
    exact .returned hv
  | stopped slot label =>
    rcases slot with rfl | hv
    · rw [filled old]
      exact .stopped old label
    · rw [unchanged hv]
      exact .stopped (.inr hv) label
  | continued slot label =>
    rcases slot with rfl | hv
    · rw [filled old]
      exact .continued old label
    · rw [unchanged hv]
      exact .continued (.inr hv) label

theorem overwrite (hv : v.ok = true) (hr : r.ok = true) :
    op {} "res_overwrite_value_if_empty" [v,r] = fill v r :=
  compute_eq r473 (both_ok hv hr) rfl

theorem if_throw (latest : Result s r) (kind : (r.atN 0).tag = "restype_throw") :
    fill v r = r := by
  cases latest with
  | raised hv => exact unchanged hv _ _ _
  | normal => exact False.elim ((by decide : "restype_normal" ≠ "restype_throw") kind)
  | returned => exact False.elim ((by decide : "restype_return" ≠ "restype_throw") kind)
  | stopped => exact False.elim ((by decide : "restype_break" ≠ "restype_throw") kind)
  | continued => exact False.elim ((by decide : "restype_continue" ≠ "restype_throw") kind)

theorem abort_enabled (state : StateOK s) (well : Result s r) (abrupt : Abrupt r) :
    op {} "abort" [done s r] = yes := by
  rcases terminal_cases well with ⟨_,_,rfl⟩ | ⟨_,yes⟩
  · exact False.elim (abrupt rfl)
  · exact compute_eq r74 (single_ok (Outcome.clean (.terminated state well))) yes

end JsProof.JSCert.Typed.Invariant.Sequence
