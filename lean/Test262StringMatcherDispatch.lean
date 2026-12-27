import Test262StringMatcherCapture

/-! The checker evaluates the complete protocol preflight, including
IsRegExp and the global flag. No ToString of the calling receiver or
fallback occurs when the selected method has returned. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringMatcher
open Objects
open StringScripts (State World)

def observe (p : Script) (i : ObjectId) (out : Strings.Protocol.Result State) : Bool :=
  match out.1 with
  | .normal (some v) =>
    decide (v = result ∧ v ≠ .object i ∧ out.2.extra.count "call" = 1) &&
      StringHook.observe (p.input i) out.2 p.observations
  | _ => false

def run (p : Script) : Bool :=
  p.rx.valid && p.method.global &&
    match prepare p with
    | none => false
    | some (i,r) => match Strings.Protocol.run .es2025 (ops r.scope) (p.input i) r.heap with
      | none => false
      | some out => observe p i out

structure Recorded (p : Script) (i : ObjectId) (r : StringFlags.Realm) (t : World) : Prop where
  dispatched : ∀ ed, Strings.Protocol.Executed ed (ops r.scope) (p.input i) r.heap
    (.normal (some result),t)
  receiver : result ≠ .object i
  saved : ∃ before u, Strings.Protocol.getV (ops r.scope) before (p.input i) =
      some (.normal closure,u) ∧ StringHook.Captured u (.object i) (p.input i).actuals t
  calls : t.extra.count "call" = 1
  count : ∀ n, p.observations.count = some n → t.extra.count "call" = n
  length : (p.input i).actuals.length = p.observations.length
  arguments : (p.input i).actuals = p.observations.values.map Objects.Value.primitive

theorem recorded {p : Script} {r : StringFlags.Realm}
    (ok : Strings.Protocol.run .es2025 (ops r.scope) (p.input i) r.heap = some out)
    (reported : observe p i out = true) : Recorded p i r out.2 := by
  obtain ⟨c,t⟩ := out
  rw [observe] at reported
  split at reported
  next v eq =>
    change c = _ at eq
    subst c
    rw [Bool.and_eq_true,decide_eq_true_eq,StringHook.observe,Bool.and_eq_true,
        decide_eq_true_eq] at reported
    obtain ⟨⟨rfl,distinct,once⟩,⟨size,vals⟩,count⟩ := reported
    refine ⟨?_,distinct,(capture (Strings.Protocol.run_iff.mp ok)).2,once,?_,size,vals⟩
    · intro ed
      cases ed with
      | es2025 => exact Strings.Protocol.run_iff.mp ok
      | tc39_3009 =>
        rw [Strings.Protocol.object_agreement (show (p.input i).pattern = .object i from rfl)] at ok
        exact Strings.Protocol.run_iff.mp ok
    · intro n selected
      rw [selected] at count
      exact of_decide_eq_true count
  next => cases reported

def Captured (p : Script) := p.rx.valid = true ∧ p.method.global = true ∧
  StringEdition.Listed p.method ∧ ∃ i r t, Prepared p i r ∧ Recorded p i r t

theorem captured (ok : run p = true) : Captured p := by
  rw [run,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨ok.1.1,ok.1.2,StringEdition.listed _,?_⟩
  have resultOk := ok.2
  split at resultOk
  next => cases resultOk
  next i r start =>
    split at resultOk
    next => cases resultOk
    next _ done => exact ⟨i,r,_,prepared start,recorded done resultOk⟩

end JsProof.Test262.StringMatcher
