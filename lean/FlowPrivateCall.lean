import FlowPrivateAgreement

/-! The class profile supplies a single primitive argument. A getter
can throw before the call or produce a primitive that fails IsCallable.
Both paths keep the effects of the getter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Brand.Profile
open Test262
open Values (Datum)
open Objects (Object)

def Calls (sys : Machine) (s : World) (h : Classes.Store) (a : Classes.Address)
    (f : Classes.Apply) (x : Datum) : Prop :=
  match Classes.findSlot h a with
  | some (.method id) => Invokes sys s h a f id x [.primitive x]
  | _ => Reads sys s h a f

def call (a : Classes.Address) (x : Datum) : Action Val :=
  Act.bind (readAt (address a)) fun v => Act.invoke v (.object a.receiver) [.primitive x]

variable {s t : World} {h : Classes.Store} {a : Classes.Address} {f : Classes.Apply}
  {o : Object} {sys : Machine} {x : Datum} {m : Module} {out : Reply}

theorem call_target (m : Module) (a : Classes.Address) (x : Datum) :
    callTarget m (.ref (.hidden (.object a.receiver) a.owner a.label))
      (Act.pure [.primitive x]) = call a x := rfl

theorem attempted {raw : Option Classes.Computed}
    (read : Compatible sys s (readAt (address a)) raw) :
    Compatible sys s (call a x) (do
      let result ← raw
      result.bind (fun _ next => some (.typeError,next))) := by
  intro r eq
  cases raw with
  | none => cases eq
  | some p =>
    obtain ⟨res,w⟩ := p
    obtain ⟨u,done,post⟩ := read _ rfl
    cases res with
    | normal v =>
      cases eq
      exact ⟨_,done.thenDo (k := fun v => Act.invoke v (.object a.receiver) [.primitive x])
        .done,post⟩
    | typeError | throwValue =>
      cases eq
      exact ⟨_,done.aborted,post⟩

theorem private_call (same : Related s h) (live : h.node a.receiver = some o)
    (callbacks : Calls sys s h a f x) :
    Compatible sys s (call a x) (Classes.privateCall f h a x) := by
  rw [Classes.privateCall]
  rw [Calls] at callbacks
  have valid : s.heap.node (address a).receiver = some o := same.live live
  have link := same.find a
  cases seen : Classes.findSlot h a with
  | none =>
    rw [seen] at link
    exact Compatible.immediate (missing_read valid link).aborted same
  | some v =>
    rw [seen] at link callbacks
    cases v with
    | method i =>
      intro r eq
      obtain ⟨u,done,post⟩ := callbacks r eq
      refine ⟨u,?_,post⟩
      rw [call,Runs.after_value (read_method (f := i) valid link)]
      exact done
    | field v =>
      apply Compatible.immediate _ same
      rw [call,Runs.after_value (read_field (x := .primitive v) valid link)]
      exact .done
    | setter i =>
      apply Compatible.immediate _ same
      rw [call]
      apply Runs.aborted
      rw [readAt,inspect_iff valid,link]
      exact .done
    | getter i | accessor i _ =>
      have ok := read (f := f) same live callbacks
      rw [Classes.privateRead,seen] at ok
      exact attempted (x := x) ok

theorem call_result (same : Related s h) (live : h.node a.receiver = some o)
    (callbacks : Calls sys s h a f x) {r : Classes.Computed}
    (result : Classes.privateCall f h a x = some r)
    (ran : Runs sys (callTarget m (.ref (.hidden (.object a.receiver) a.owner a.label))
      (Act.pure [.primitive x])) s out t) :
    out = reply Objects.Value.primitive r.1 ∧ Related t r.2 :=
  (private_call same live callbacks r result).exact ran

end JsProof.Flow.Brand.Profile
