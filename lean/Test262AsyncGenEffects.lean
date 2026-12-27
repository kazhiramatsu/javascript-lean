import Test262AsyncGenSegments

/-! A frame for every successful reaction. In particular a failed assertion
    or destructuring error may schedule iterator closing but cannot mimic
    a completed body iteration. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncGen
open Async (bind_some)
variable {s t : World} {id : Nat} {p : Program} {item : Option Item}

theorem Segment.fromChecks {env : Env} {tests : List Assertion}
    (h : checks p env s tests = some t) : Segment 0 s t := by
  induction tests generalizing s with
  | nil =>
    rw [checks] at h
    exact Block.counted (pull h)
  | cons a rest ih =>
    rw [checks.eq_def] at h
    obtain ⟨ok,_,h⟩ := bind_some h
    let kind := match a with | .same .. => "S" | .free _ => "R"
    have logged := check s ok kind
    cases ok with
    | true => exact logged.trans (ih h)
    | false => exact logged.trans (close h)

theorem Segment.fromConsume (h : consume p s item = some t) : Segment 0 s t := by
  cases item with
  | none => rw [consume] at h; exact finish h
  | some x =>
    rw [consume] at h
    obtain ⟨bound,_,h⟩ := bind_some h
    cases bound with
    | abrupt e env =>
      have done := close h
      exact done
    | bound env =>
      cases mode : p.body with
      | ret =>
        rw [mode] at h
        have done := close h
        exact done
      | count tests =>
        rw [mode] at h
        have done := fromChecks h
        exact done

theorem Segment.fromObserverCheck {ok : Bool} (h : observeCheck s id ok = some t) :
    Segment 0 s t := by
  have logged := check s ok "S"
  unfold observeCheck at h
  cases ok with
  | true => exact logged.trans (settle h)
  | false => exact logged.trans (reject h)

theorem Segment.fromObserve {o : Observer} {r : Async.Outcome}
    (h : observe s id o r = some t) : Segment 0 s t := by
  cases o with
  | count n =>
    cases r with
    | fulfilled v => rw [observe] at h; exact fromObserverCheck h
    | rejected reason => rw [observe] at h; exact (report s reason).trans (settle h)
  | rejects e =>
    cases r with
    | fulfilled v => rw [observe] at h; exact reject h
    | rejected reason =>
      rw [observe] at h
      obtain ⟨_,_,h⟩ := bind_some h
      exact fromObserverCheck h
  | rejectsAfter n e msg =>
    cases r with
    | fulfilled v =>
      rw [observe] at h
      exact (report s (.scalar (.text msg))).trans (settle h)
    | rejected reason =>
      rw [observe] at h
      split at h
      · exact (check s false "S").trans (reject (id := id) (e := .testError) h)
      · obtain ⟨_,_,h⟩ := bind_some h
        exact (check s true "S").trans (fromObserverCheck h)
  | closed expected =>
    cases r with
    | fulfilled v =>
      rw [observe] at h
      obtain ⟨_,_,h⟩ := bind_some h
      have result := fromObserverCheck h
      exact result
    | rejected reason => rw [observe] at h; exact settle h

theorem Segment.fromJob {j : Async.Job Tag} (h : handle p s j = some t) :
    Segment 0 s t := by
  obtain ⟨tag,r⟩ := j
  cases tag with
  | unwrap adapter value key done =>
    cases r with
    | rejected reason => cases h
    | fulfilled v =>
      rw [handle] at h
      obtain ⟨_,_,h⟩ := bind_some h
      have entry := result (s.push .unwrap) key ⟨value,done⟩
      exact ((push s .unwrap rfl rfl).trans entry).trans (settle h)
  | resume key item =>
    cases r with
    | rejected reason => cases h
    | fulfilled v =>
      cases v with
      | object obj =>
        rw [handle] at h
        obtain ⟨_,_,h⟩ := bind_some h
        obtain ⟨_,_,h⟩ := bind_some h
        obtain ⟨_,_,h⟩ := bind_some h
        exact (push s .resume rfl rfl).trans (fromConsume h)
      | _ => cases h
  | delegate key item dest =>
    cases r with
    | rejected reason => cases h
    | fulfilled v =>
      cases v with
      | object obj =>
        rw [handle] at h
        obtain ⟨_,_,h⟩ := bind_some h
        obtain ⟨_,_,h⟩ := bind_some h
        obtain ⟨_,_,h⟩ := bind_some h
        exact publish h
      | _ => cases h
  | receive item =>
    cases r with
    | rejected reason => cases h
    | fulfilled v =>
      cases v with
      | object obj =>
        rw [handle] at h
        obtain ⟨_,_,h⟩ := bind_some h
        obtain ⟨_,_,h⟩ := bind_some h
        obtain ⟨_,_,h⟩ := bind_some h
        obtain ⟨_,_,h⟩ := bind_some h
        exact (push s .resume rfl rfl).trans (fromConsume h)
      | _ => cases h
  | returnValue dest =>
    cases r with
    | rejected reason => cases h
    | fulfilled v =>
      cases v with
      | scalar d =>
        cases d with
        | undef => rw [handle] at h; exact returnValue h
        | _ => cases h
      | _ => cases h
  | adapterClosed key dest =>
    cases r with
    | rejected reason => cases h
    | fulfilled v =>
      cases v with
      | object obj =>
        rw [handle] at h
        obtain ⟨_,_,h⟩ := bind_some h
        obtain ⟨_,_,h⟩ := bind_some h
        exact adapterClosed h
      | _ => cases h
  | delegateClosed reason =>
    cases r with
    | rejected reason => cases h
    | fulfilled v =>
      cases v with
      | object obj =>
        rw [handle] at h
        obtain ⟨_,_,h⟩ := bind_some h
        obtain ⟨_,_,h⟩ := bind_some h
        exact (push s .closed rfl rfl).trans (finish h)
      | _ => cases h
  | closed key reason =>
    cases r with
    | rejected reason => cases h
    | fulfilled v =>
      cases v with
      | object obj =>
        rw [handle] at h
        obtain ⟨_,_,h⟩ := bind_some h
        obtain ⟨_,_,h⟩ := bind_some h
        exact (push s .closed rfl rfl).trans (finish h)
      | _ => cases h
  | inspect dest =>
    rw [handle] at h
    exact (push s .inspect rfl rfl).trans (fromObserve h)
  | done dest =>
    cases r with
    | fulfilled v | rejected v =>
      rw [handle] at h
      exact ((push s .notify rfl rfl).trans (report (s.push .notify) v)).trans (settle h)

end JsProof.Test262.AsyncGen
