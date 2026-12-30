import Test262IntlDurationRejectRead
import Test262IntlUnboundMethodsExtract

/-!
Carry the same initialized DurationFormat through each assertion. Reading the inherited method precedes argument creation. All well-branded invocations reach duration conversion and all expected throws are independent of the positive formatting continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationReject
open Values Objects


open GeneratorMeta (V key)
open Intl.Duration (Input Store Fails fails fails_sound)
open IntlUnboundMethods (API tagged ops installed)
open IntlBrand (r live empty)
def api (parts : Bool) : API := if parts then .durationParts else .duration
def holder (f : API) := IntlBrand.plain.put (key f.name) (f.site.field r.function)

structure Stable (f : API) (h : Store) : Prop where
  root : h.node 0 = some {}
  parent : h.node r.holder = some (holder f)
  receiver : h.node 11 = some tagged

theorem stable (f : API) : Stable f f.created := ⟨rfl,rfl,rfl⟩

variable {f : API} {h : Store}

theorem Stable.allocate (ok : Stable f h) (o : Object) : Stable f (h.allocate o).2 :=
  ⟨Heap.allocate_preserves ok.root _,Heap.allocate_preserves ok.parent _,Heap.allocate_preserves ok.receiver _⟩

theorem Stable.after (ok : Stable f h) (x : Input) : Stable f (x.after h) := by
  cases x with
  | scalar => exact ok
  | bag => exact ok.allocate _

structure Assertion (f : API) (h : Store) (x : Trial) : Prop where
  read : ∀ call, Get call h 11 (key f.name) (.object 11) 2 (.normal (.object r.function),h)
  branded : ∀ A (k : Intl.Entry.After Unit A),
    Intl.enter f.slots f.service.name (.object 11) [x.arg.value h] (x.arg.after h) k =
      k 11 [x.arg.value h] (x.arg.after h)
  thrown : Fails h x.arg x.fault
  after : Stable f (x.arg.after h)

def Trial.check (x : Trial) := fails x.arg x.fault

theorem asserted {row : Trial} (before : Stable f h) (ok : row.check = true) :
    Assertion f h row := by
  refine ⟨?_,fun _ k => Intl.accepts ((installed f).branded empty) k,
    fails_sound ok before.root,before.after _⟩
  intro call
  exact ⟨_,.parent before.receiver rfl rfl (.own before.parent (Object.own_put _ _ _)),.data⟩

inductive Series (f : API) : Store → List Trial → Store → Prop where
  | stop : Series f s [] s
  | next : Assertion f s x → Series f (x.arg.after s) xs t → Series f s (x::xs) t

theorem series {xs : List Trial} (ok : xs.all Trial.check = true) (before : Stable f h) :
    ∃ t, Series f h xs t ∧ Stable f t := by
  induction xs generalizing h with
  | nil => exact ⟨h,.stop,before⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have first := asserted before ok.1
    obtain ⟨u,rest,endState⟩ := ih ok.2 first.after
    exact ⟨u,.next first rest,endState⟩
end JsProof.Test262.IntlDurationReject
