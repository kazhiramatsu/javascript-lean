import Test262TryScopeRead

/-!
Direct eval in the parameter default has only the underscore parameter above the already-declared global var x. The inner var declaration is actually parsed, instantiated in caller scope and assigned before the parameter probe is saved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryScope
open ParameterScope (Store globals parameters variables Resolves Region)
open JsProof.Values (Text)
open GeneratorMeta (unpack repack)

theorem global_path {s x r} (path : Resolves s x globals r) : r = .global := by
  cases path with
  | here => rfl
  | parent _ impossible => cases impossible

theorem Changed.global_only {s a t} (ok : Changed globals s a t) :
    t.parameter = s.parameter := by
  cases ok with
  | initX eq _ => cases eq;rfl
  | assign path _ | capture path _ => cases global_path path;rfl

theorem Effects.global_only {s as t} (ok : Effects globals as s t) :
    t.parameter = s.parameter := by
  induction ok with
  | nil => rfl
  | cons hit _ ih => exact ih.trans hit.global_only

theorem hoisted (names : List String) (s : Store) :
    (hoist names s).parameter = s.parameter := by
  induction names generalizing s with
  | nil => rfl
  | cons name more ih => exact ih _

theorem initial_parameter (p : Program) : p.initial.parameter = [] :=
  hoisted p.destinations {}

theorem eval_default {s : Store} {code payload t}
    (clear : s.parameter = [])
    (hit : enter s (.defaults false (some code)) payload = some t) :
    payload = .items [] ∧
    ∃ v w, ScopeEval.Performed false [["_"]] code ⟨⟨"x",some v⟩,.caller⟩ ∧
      save "probeParam" parameters ((s.put .parameter "_" none).put .global "x"
        (some (.value v))) = some w ∧
      t = w.put .parameter "_" (some (.function ⟨parameters,"x"⟩)) := by
  cases payload with
  | items xs =>
    cases xs with
    | cons x xs =>
      rw [enter] at hit
      obtain ⟨_,guarded,_⟩ := unpack hit
      have valid : (x::xs).length = 0 := ScopeEval.allowed guarded
      cases valid
    | nil =>
      change (do
        let u ← evalWrite code (s.put .parameter "_" none)
        let v ← save "probeParam" parameters u
        pure (v.put .parameter "_" (some (.function ⟨parameters,"x"⟩)))) = some t at hit
      obtain ⟨u,ev,hit⟩ := unpack hit
      obtain ⟨w,kept,last⟩ := unpack hit
      have absent : (s.put .parameter "_" none).slot .parameter "x" = none := by
        rw [Store.put_distinct _ _ (by decide : "x" ≠ "_")]
        change Defaults.lookup "x" s.parameter = none
        rw [clear];rfl
      obtain ⟨x,performed,rfl⟩ := eval_evidence ev absent
      exact ⟨rfl,x,w,performed,kept,(Option.some.inj last).symm⟩
  | _ => cases hit

theorem dynamic_catch {p : Program} {t code} (ok : p.Executed t)
    (hasCode : p.pattern.code = some code) :
    p.thrown = .items [] ∧
      ∃ x, ScopeEval.Performed false [["_"]] code ⟨⟨"x",some x⟩,.caller⟩ := by
  obtain ⟨s,a,u,_,before,attempt,hit,_⟩ := ok
  have clear := attempt.global_only.trans (before.global_only.trans (initial_parameter p))
  cases pat : p.pattern with
  | defaults first source =>
    rw [pat] at hasCode hit
    cases hasCode
    cases first with
    | false =>
      obtain ⟨payload,x,_,inner,_⟩ := eval_default clear hit
      exact ⟨payload,x,inner⟩
    | true =>
      cases thrown : p.thrown with
      | items items =>
        rw [thrown,enter] at hit
        obtain ⟨_,_,hit⟩ := unpack hit
        cases items <;> dsimp only [asArray,List.map,ForOf.Lexical.atValue,Objects.Value.undef,
          ite_eq_left rfl] at hit <;>
          obtain ⟨_,_,hit⟩ := unpack hit <;>
          obtain ⟨_,_,hit⟩ := unpack hit <;>
          obtain ⟨_,guarded,_⟩ := unpack hit <;> cases guarded
      | _ => rw [thrown] at hit;cases hit
  | _ => rw [pat] at hasCode;cases hasCode

end JsProof.Test262.TryScope
