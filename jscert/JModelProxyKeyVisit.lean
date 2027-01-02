import JModelProxyKeyMethods

/-! A true test traverses the entire key list. A false test
preserves the store just after the first non-passing query. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyKeySequence
open Objects (Heap ObjectId Object Descriptor Key Outcome)
open Objects.Properties (Fields)
open Objects.Integrity (ordinary Task)
open Flow.Effect (Implements)
open Flow.Linear (machine effect runs_iff sequence)
open Flow.ObjectEffect (next chain)
open ProxyTransfer (Code Feeds)
open ProxyCommit (Stage stage)
variable {S A : Type}
open Flow.Integrity (Methods visit start run walk)
open Flow (Runs)
variable {m : Methods S Empty Empty} {task : Task} {ks : List Key}
  {h t u : Heap S} {id : ObjectId} {b : Bool}

theorem then_ok {B : Type} {p : Code S A} {f : A → Code S B} {x : B} :
    Stage (next p f) h x t ↔ ∃ y u, Stage p h y u ∧ Stage (f y) u x t := by
  rw [stage,next,Runs.bind_iff]
  constructor
  · rintro ⟨reply,u,seen,done⟩
    cases reply with
    | normal y => exact ⟨_,_,stage.mpr seen,stage.mpr done⟩
    | _ => cases done
  · rintro ⟨y,u,seen,done⟩
    exact ⟨_,_,stage.mp seen,stage.mp done⟩

inductive Visits (m : Methods S Empty Empty) (i : ObjectId) (task : Task) :
    Heap S → List Key → Bool → Heap S → Prop where
  | finished {h : Heap S} : Visits m i task h [] true h
  | stopped {h t : Heap S} {k : Key} {rest : List Key} : Stage (visit m i k task) h false t →
      Visits m i task h (k::rest) false t
  | step {h u t : Heap S} {k : Key} {rest : List Key} {result : Bool} : Stage (visit m i k task) h true u →
      Visits m i task u rest result t → Visits m i task h (k::rest) result t

theorem visits : Stage (walk m id task ks) h b t ↔ Visits m id task h ks b t := by
  induction ks generalizing h with
  | nil =>
    rw [walk,stage]
    exact ⟨fun a => by cases a;exact .finished,fun a => by cases a;exact .done⟩
  | cons k rest ih =>
    rw [walk,then_ok]
    constructor
    · rintro ⟨passed,u,ran,more⟩
      cases passed with
      | true => exact .step ran (ih.mp more)
      | false =>
        have endRun : Runs machine (.done (Objects.Completion.normal false)) u (.normal b) t :=
          stage.mp more
        cases endRun
        exact .stopped ran
    · intro path
      cases path with
      | step hit tail => exact ⟨true,_,hit,ih.mpr tail⟩
      | stopped hit => exact ⟨false,_,hit,stage.mpr .done⟩

def Started (m : Methods S Empty Empty) (i : ObjectId) (task : Task)
    (h : Heap S) (b : Bool) (t : Heap S) :=
  (Stage (start m i task) h false t ∧ b = false) ∨
    ∃ a ks u, Stage (start m i task) h true a ∧ Stage (m.keys i) a ks u ∧
      Visits m i task u ks b t

theorem started : Stage (run m id task) h b t ↔ Started m id task h b t := by
  rw [run,then_ok]
  constructor
  · rintro ⟨passed,u,first,tail⟩
    cases passed with
    | false =>
      have endRun : Runs machine (.done (Objects.Completion.normal false)) u (.normal b) t :=
        stage.mp tail
      cases endRun
      exact .inl ⟨first,rfl⟩
    | true =>
      obtain ⟨ks,a,keys,left⟩ := then_ok.mp tail
      exact .inr ⟨_,_,_,first,keys,visits.mp left⟩
  · rintro (⟨stop,rfl⟩|⟨a,ks,u,first,keys,tail⟩)
    · exact ⟨false,_,stop,stage.mpr .done⟩
    · exact ⟨true,a,first,then_ok.mpr ⟨ks,u,keys,visits.mpr tail⟩⟩

end JsProof.JSCert.Registered.ProxyKeySequence
