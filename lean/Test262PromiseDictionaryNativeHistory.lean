import Test262PromiseDictionaryLedger
import Test262AsyncPromise
import Test262Reaction

/-!
A compositional bridge from the per-key ledger to a native Promise queue. The ledger proofs remain independent of job timing. Each queued callback appends one event and its actual signal; no final heap equality needs re-computation by the replay kernel.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
open PromiseDictionaryLedger (begin step run Event Signal Played)

structure History where
  original : Store
  active : PromiseDictionaryLedger.State
  events : List Event := []
  signals : List Signal := []

def history (h : Store) : History := ⟨h,begin h,[],[]⟩

def Consistent (op : Variant) (s : History) : Prop :=
  Played op (begin s.original) s.events s.signals s.active

def advance (op : Variant) (s : History) (e : Event) : Option (Signal × History) := do
  let (pulse,t) ← step op s.active e
  return (pulse,⟨s.original,t,s.events ++ [e],s.signals ++ [pulse]⟩)

variable {op : Variant} {old next : History} {pulse : Signal}

theorem initial (op : Variant) (h : Store) : Consistent op (history h) := .done

theorem append {s t u : PromiseDictionaryLedger.State} {events signals e}
    (p : Played op s events signals t) (one : PromiseDictionaryLedger.Step op t e pulse u) :
    Played op s (events ++ [e]) (signals ++ [pulse]) u := by
  induction p with
  | done => exact .next one .done
  | next a _ ih => exact .next a (ih one)

theorem consistent {e : Event} (ready : Consistent op old)
    (out : advance op old e = some (pulse,next)) :
    Consistent op next ∧ PromiseDictionaryLedger.Step op old.active e pulse next.active := by
  unfold advance at out
  obtain ⟨⟨p,t⟩,f,ok⟩ := Async.bind_some out
  cases ok
  have transition := PromiseDictionaryLedger.step_iff.mp f
  exact ⟨append ready transition,transition⟩

structure Guaranteed (state : History) : Prop where
  balanced : state.active.Valid
  order : state.active.keys = PromiseDictionaryLedger.additions state.events
  single : PromiseDictionaryLedger.resolutions state.signals ≤ 1
  complete : PromiseDictionaryLedger.resolutions state.signals = 1 ↔
    state.active.scanning = false ∧ PromiseDictionaryLedger.holes state.active.entries = 0

theorem guaranteed (ok : Consistent op old) : Guaranteed old :=
  let ran := PromiseDictionaryLedger.played_iff.mpr ok
  let result := PromiseDictionaryLedger.lifetime ran
  ⟨result.1,result.2.1,result.2.2,PromiseDictionaryLedger.complete ran⟩
end JsProof.Test262.PromiseDictionaryNative
