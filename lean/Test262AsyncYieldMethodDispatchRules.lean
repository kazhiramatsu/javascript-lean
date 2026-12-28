import Test262AsyncYieldMethodEnterRules

/-!
Dispatch covers the normal, abrupt and adoption paths of a manual
delegate and the separate sync-to-async adapter path. A signal after
the empty iterator carries no argument on success.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncYieldMethod
open Async (Outcome unitResult)

def reported (s : State) (args : List Async.Value) := {s with reports := s.reports ++ [args]}

inductive Dispatch (p : Program) (f : Nat) (s : State) : Job → State → Ops → Prop
  | record {i id v t ops} : ResumeRecord p.form s f i id v t ops →
      Dispatch p f s (.record i id,.fulfilled v) t ops
  | unwrap {i v t ops} : Unwrap s f i v t ops →
      Dispatch p f s (.unwrapped i,.fulfilled v) t ops
  | explicit {i v t ops} : Finish s i v t ops →
      Dispatch p f s (.explicit i,.fulfilled v) t ops
  | missing {i v t ops} : Finish s i v t ops →
      Dispatch p f s (.missing i,.fulfilled v) t ops
  | wrap : Dispatch p f s (.wrap,unit) s [.settle 2 (.fulfilled (.object 21))]
  | adapter {t ops} : Delivery s 0 .undef true t ops →
      Dispatch p f s (.adapter,.fulfilled (.object 21)) t ops
  | empty : Dispatch p f s (.emptyDone,.fulfilled (.object 32)) (reported s []) [.settle 1 unit]
  | adapterFailure {e} : Dispatch p f s (.emptyDone,.rejected e) (reported s [e]) [.settle 1 unit]
  | enter {v t ops} : Enter f s p.form v t ops → Dispatch p f s (.enter,.fulfilled v) t ops
  | pass {v} : Dispatch p f s (.passthrough,.fulfilled v) s [.settle 2 (.fulfilled v)]
  | failed {e} : Dispatch p f s (.passthrough,.rejected e) (reported s [e]) [.settle 2 unit]
  | convert {target v} : Dispatch p f s (.convert target,.fulfilled v)
      s [.settle target (.fulfilled (.scalar (.number (.ofNat 3))))]
  | adopt {source target} : Dispatch p f s (.adopt source target,unit)
      s [.alloc,.on source (.forward target f)]
  | forward {target child r} : Dispatch p f s (.forward target child,r)
      s [.settle target r,.settle child unit]
  | check {slot r t ops} : Observe p s slot r t ops → Dispatch p f s (.check slot,r) t ops
  | signal {slot v} : Dispatch p f s (.signal slot,.fulfilled v) (reported s [v]) [.settle slot unit]
  | error {slot e} : Dispatch p f s (.signal slot,.rejected e) (reported s [e]) [.settle slot unit]

theorem dispatch_complete {p f s j t ops} (h : Dispatch p f s j t ops) :
    dispatch p f s j = some (t,ops) := by
  cases h with
  | record step => exact record_iff.mpr step
  | unwrap step => exact unwrap_iff.mpr step
  | explicit step | missing step => exact finish_iff.mpr step
  | adapter step => exact resolve_iff.mpr step
  | enter step => exact enter_iff.mpr step
  | check step => exact observe_iff.mpr step
  | _ => rfl

theorem dispatch_sound {p f s j t ops} (h : dispatch p f s j = some (t,ops)) :
    Dispatch p f s j t ops := by
  obtain ⟨tag,r⟩ := j
  cases tag with
  | record =>
    cases r with
    | fulfilled => exact .record (record_iff.mp h)
    | rejected => cases h
  | unwrapped =>
    cases r with
    | fulfilled => exact .unwrap (unwrap_iff.mp h)
    | rejected => cases h
  | explicit =>
    cases r with
    | fulfilled => exact .explicit (finish_iff.mp h)
    | rejected => cases h
  | missing =>
    cases r with
    | fulfilled => exact .missing (finish_iff.mp h)
    | rejected => cases h
  | wrap =>
    cases r with
    | fulfilled v =>
      cases v with
      | scalar x => cases x <;> cases h; exact .wrap
      | _ => cases h
    | rejected => cases h
  | adapter =>
    cases r with
    | fulfilled v =>
      cases v with
      | object n =>
        by_cases ok : n = 21
        · subst n; exact .adapter (resolve_iff.mp h)
        · rw [dispatch] at h
          · cases h
          all_goals intros; rename_i eq; cases eq <;> exact ok rfl
      | _ => cases h
    | rejected => cases h
  | emptyDone =>
    cases r with
    | fulfilled v =>
      cases v with
      | object n =>
        by_cases ok : n = 32
        · subst n; cases h; exact .empty
        · rw [dispatch] at h
          · cases h
          all_goals intros; rename_i eq; cases eq <;> exact ok rfl
      | _ => cases h
    | rejected => cases h; exact .adapterFailure
  | enter =>
    cases r with
    | fulfilled => exact .enter (enter_iff.mp h)
    | rejected => cases h
  | passthrough =>
    cases r <;> cases h
    · exact .pass
    · exact .failed
  | convert =>
    cases r with
    | fulfilled => cases h; exact .convert
    | rejected => cases h
  | adopt =>
    cases r with
    | fulfilled v =>
      cases v with
      | scalar x => cases x <;> cases h; exact .adopt
      | _ => cases h
    | rejected => cases h
  | forward => cases h; exact .forward
  | check => exact .check (observe_iff.mp h)
  | signal =>
    cases r <;> cases h
    · exact .signal
    · exact .error

end JsProof.Test262.AsyncYieldMethod
