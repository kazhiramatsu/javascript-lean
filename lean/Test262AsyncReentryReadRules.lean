import Test262AsyncReentryInspectRules

/-!
The first result handler issues another next() before settling its child.
The return branch checks the ready flag. The throw branch remembers the
error identity, which a later assertion can observe.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncReentry
open Async (Outcome unitResult)

open AsyncGeneratorQueue (Response Continuation Step Cursor beginRequest resume)
open AsyncGeneratorRequests (Buffer ended)
open Values (Datum)

def Checked (s : Actor) := ∀ x ∈ s.checks, x = true

theorem checked_iff {s : Actor} : s.checks.all id = true ↔ Checked s :=
  Values.checked_all id _

inductive First (f : Nat) (a : Actor) (out : Outcome) (dst : Nat) :
    Program → Actor → List Op → Prop
  | request {v i tail test last x d b ops} :
      Delivery a 0 out (.item x d) → Checked (resultFields a x d test) →
      LastRequest (resultFields a x d test) f b ops →
      First f a out dst (.nested v i tail test last) b
        (ops ++ [.alloc,.on f (.last f (f+1)),.alloc,.on (f+1) (.report (f+2))] ++
          [.settle dst unitResult])

theorem first_iff {p f a out dst b ops} :
    first p f a out dst = some (b,ops) ↔ First f a out dst p b ops := by
  constructor
  · intro h
    cases p with
    | one | message => cases h
    | nested v i tail test last =>
      rw [first] at h
      obtain ⟨r,d,h⟩ := AsyncEdge.bind_some h
      cases r with
      | reject => cases h
      | item x done =>
        obtain ⟨_,ok,h⟩ := AsyncEdge.bind_some h
        obtain ⟨⟨_,_⟩,step,h⟩ := AsyncEdge.bind_some h
        cases h
        exact .request (delivered_iff.mp d) (checked_iff.mp (AsyncEdge.guard_true ok))
          (lastRequest_iff.mp step)
  · rintro ⟨d,ok,step⟩
    rw [first,delivered_iff.mpr d]
    dsimp only [bind,Option.bind]
    rw [AsyncEdge.allowed (checked_iff.mpr ok),lastRequest_iff.mpr step]
    rfl

def returned (a : Actor) (x : Async.Value) (d : Bool) (test : Fields) :=
  resultFields {a with checks := a.checks ++ [a.ready]} x d test

inductive Middle (a : Actor) (out : Outcome) (dst : Nat) : Program → Actor → Prop
  | returning {v arg test tail first last x d} :
      Delivery a 1 out (.item x d) → Checked (returned a x d test) →
      Middle a out dst (.nested v (.returning arg test) tail first last) (returned a x d test)
  | throwing {v m tail first last e} : Delivery a 1 out (.reject e) →
      Middle a out dst (.nested v (.throwing m) tail first last)
        {a with caught := some e,order := a.order+1}
  | unexpected {v m tail first last x d} : Delivery a 1 out (.item x d) →
      Middle a out dst (.nested v (.throwing m) tail first last)
        {a with reports := a.reports ++ [.testError dst]}

theorem middle_iff {p a out dst b ops} : middle p a out dst = some (b,ops) ↔
    Middle a out dst p b ∧ ops = [.settle dst unitResult] := by
  constructor
  · intro h
    cases p with
    | one | message => cases h
    | nested v i tail fst lst =>
      rw [middle] at h
      obtain ⟨r,d,h⟩ := AsyncEdge.bind_some h
      have sent := delivered_iff.mp d
      cases i with
      | returning arg test =>
        cases r with
        | reject => cases h
        | item x done =>
          obtain ⟨_,ok,h⟩ := AsyncEdge.bind_some h
          cases h
          exact ⟨.returning sent (checked_iff.mp (AsyncEdge.guard_true ok)),rfl⟩
      | throwing m =>
        cases r with
        | reject => cases h; exact ⟨.throwing sent,rfl⟩
        | item => cases h; exact ⟨.unexpected sent,rfl⟩
  · rintro ⟨h,rfl⟩
    cases h with
    | returning d ok =>
      rw [middle,delivered_iff.mpr d]
      dsimp only [bind,Option.bind]
      unfold returned at ok
      rw [AsyncEdge.allowed (checked_iff.mpr ok)]
      rfl
    | throwing d | unexpected d => rw [middle,delivered_iff.mpr d]; rfl

inductive Last (a : Actor) (out : Outcome) (request : Nat) : Program → Actor → Prop
  | read {v i tail first test x d} :
      Delivery a request out (.item x d) → Checked (resultFields a x d test) →
      Last a out request (.nested v i tail first test) (resultFields a x d test)

theorem last_iff {p a out request dst b ops} : last p a out request dst = some (b,ops) ↔
    Last a out request p b ∧ ops = [.settle dst unitResult] := by
  constructor
  · intro h
    cases p with
    | one | message => cases h
    | nested v i tail fst test =>
      rw [last] at h
      obtain ⟨r,d,h⟩ := AsyncEdge.bind_some h
      cases r with
      | reject => cases h
      | item x done =>
        obtain ⟨_,ok,h⟩ := AsyncEdge.bind_some h
        cases h
        exact ⟨.read (delivered_iff.mp d) (checked_iff.mp (AsyncEdge.guard_true ok)),rfl⟩
  · rintro ⟨⟨d,ok⟩,rfl⟩
    rw [last,delivered_iff.mpr d]
    dsimp only [bind,Option.bind]
    rw [AsyncEdge.allowed (checked_iff.mpr ok)]
    rfl

end JsProof.Test262.AsyncReentry
