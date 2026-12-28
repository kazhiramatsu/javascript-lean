import Test262AsyncReentryFlowRules

/-!
A reply belongs to the exact request whose promise carried it. The
message assignment uses the ordinary [[Set]] relation with the error
object as receiver. The truthiness of the assigned string chooses whether
the handler rejects its child.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncReentry
open Async (Outcome unitResult)

open AsyncGeneratorQueue (Response Continuation Step Cursor beginRequest resume)
open AsyncGeneratorRequests (Buffer ended)
open Values (Datum)

open GeneratorMeta (key Store)

inductive Delivery (a : Actor) (id : Nat) : Outcome → Response → Prop
  | reply {r} : a.queue.find id = some r → Delivery a id (r.result id) r

theorem delivered_iff {a id out r} : delivered a id out = some r ↔ Delivery a id out r := by
  constructor
  · intro h
    unfold delivered at h
    obtain ⟨_,found,h⟩ := AsyncEdge.bind_some h
    obtain ⟨_,eq,h⟩ := AsyncEdge.bind_some h
    cases h
    rw [AsyncEdge.guard_true eq]
    exact .reply found
  · rintro ⟨found⟩
    rw [delivered,found]
    change (show Option Response from do guard (r.result id = r.result id); pure r) = _
    rw [AsyncEdge.allowed rfl]
    rfl

def Written (s : Store) (text : Values.Text) (raises : Bool) (t : Store) :=
  Objects.Set GeneratorMeta.poisonCall s 1 (key "message")
    (.primitive (.text text)) (.object 1) 1 (.normal true,t) ∧
  raises = !Values.Text.truth text

theorem write_iff {s text raises t} :
    write s text = some (raises,t) ↔ Written s text raises t := by
  unfold Written
  rw [Objects.set_iff]
  constructor
  · intro h
    unfold write at h
    obtain ⟨⟨o,hp⟩,update,h⟩ := AsyncEdge.bind_some h
    cases o with
    | normal b => cases b <;> cases h; exact ⟨update,rfl⟩
    | _ => cases h
  · rintro ⟨update,rfl⟩
    rw [write,update]
    rfl

inductive Inspect (a : Actor) (dst : Nat) : Program → Outcome → Actor → List Op → Prop
  | shape {method out v done} : Delivery a 0 out (.item (.scalar v) done) →
      Inspect a dst (.one method true) out {a with checks := a.checks ++ [true,true,true]}
        [.settle dst unitResult]
  | assign {m out raises h} : Delivery a 0 out (.reject (.object 1)) →
      Written a.heap m raises h →
      Inspect a dst (.message m) out {a with heap := h,assignments := a.assignments ++ [m]}
        [if raises then failure dst else success dst]
  | unexpected {m out v done} : Delivery a 0 out (.item v done) →
      Inspect a dst (.message m) out a [.settle dst (.rejected (.testError dst))]

theorem inspect_iff {p a out dst b ops} :
    inspectResult p a out dst = some (b,ops) ↔ Inspect a dst p out b ops := by
  constructor
  · intro h
    unfold inspectResult at h
    obtain ⟨r,d,h⟩ := AsyncEdge.bind_some h
    have sent := delivered_iff.mp d
    cases p with
    | one method inspect =>
      cases inspect with
      | false => cases h
      | true =>
        cases r with
        | reject => cases h
        | item v done =>
          cases v with
          | scalar x =>
            cases h
            rw [(result_shape _ _).2.2]
            exact .shape sent
          | _ => cases h
    | message m =>
      cases r with
      | item => cases h; exact .unexpected sent
      | reject e =>
        cases e with
        | object id =>
          cases id with
          | zero => cases h
          | succ k =>
            cases k with
            | zero =>
              obtain ⟨⟨_,_⟩,w,h⟩ := AsyncEdge.bind_some h
              cases h
              exact .assign sent (write_iff.mp w)
            | succ => cases h
        | _ => cases h
    | nested => cases h
  · intro h
    cases h with
    | shape d => rw [inspectResult,delivered_iff.mpr d]; rfl
    | assign d w =>
      rw [inspectResult,delivered_iff.mpr d]
      change (write _ _ >>= _) = _
      rw [write_iff.mpr w]
      rfl
    | unexpected d => rw [inspectResult,delivered_iff.mpr d]; rfl

end JsProof.Test262.AsyncReentry
