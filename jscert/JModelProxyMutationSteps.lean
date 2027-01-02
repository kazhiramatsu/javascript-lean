import JModelProxyMutationStages
import JModelAssignSeries
import JModelSeries

/-! Consume only a normal completion. The caller supplies a Boolean
test, so a false internal result can still be observed as a successful
strict-mode error assertion. The returned heap remains available. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyCommit
open Objects (Heap ObjectId Descriptor Key Outcome)
open Objects.Properties (Fields truthy)
open Objects.Proxies (honorsOwn honorsWrite checked)
open Objects.Proxies.Presence (keyValue)
open Objects.Proxies.Forward.Mutations (API)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code Select Selects Base Trap Directly Traps through through_iff)
variable {S A : Type} {h u t : Heap S} {api : API S} {i n : Nat}
  {k : Key} {v : V} {fields : Fields}
variable {m : Methods S}
open TransferVM (Walk)
abbrev Command (S : Type) := Flow.Linear.Code (Heap S) Unit

def expect (p : Code S A) (test : A → Bool) : Command S :=
  p.bind fun
    | .normal x => Flow.Linear.insist (test x) (.done ())
    | _ => .blocked "unexpected abrupt completion"

theorem expect_iff {p : Code S A} {test : A → Bool} :
    Runs machine (expect p test) h () t ↔ ∃ x, Stage p h x t ∧ test x = true := by
  rw [expect,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,invoke,done⟩
    cases out with
    | normal x =>
      change Runs machine (Flow.Linear.insist (test x) (.done ())) u () t at done
      rw [Flow.Linear.insist] at done
      cases eq : test x <;> rw [eq] at done <;> cases done
      exact ⟨x,stage.mpr invoke,eq⟩
    | _ => cases done
  · rintro ⟨x,invoke,eq⟩
    refine ⟨_,_,stage.mp invoke,?_⟩
    change Runs machine (Flow.Linear.insist (test x) (.done ())) t () t
    rw [Flow.Linear.insist,eq]
    exact .done

theorem equal {p : Code S A} {test : A → Bool} {expected : A}
    (ok : ∀ x, test x = true ↔ x = expected) :
    Runs machine (expect p test) h () t ↔ Runs machine p h (.normal expected) t := by
  rw [expect_iff]
  exact ⟨fun ⟨x,seen,yes⟩ => (ok x).mp yes ▸ stage.mp seen,
    fun seen => ⟨_,stage.mpr seen,(ok _).mpr rfl⟩⟩

theorem bool {p : Code S Bool} {b : Bool} :
    Runs machine (expect p (fun x => decide (x = b))) h () t ↔
      Runs machine p h (.normal b) t :=
  equal (fun _ => decide_eq_true_iff)

def demand (p : Heap S → Bool) : Command S :=
  .read fun h => Flow.Linear.insist (p h) (.done ())

theorem demanded {p : Heap S → Bool} :
    Runs machine (demand p) h () t ↔ p h = true ∧ h = t := by
  rw [demand,Runs.read_iff,Flow.Linear.insist]
  cases p h
  · exact ⟨fun bad => (by cases bad),fun bad => (by cases bad.1)⟩
  · exact Runs.done_iff.trans ⟨fun yes => ⟨rfl,yes.2⟩,fun yes => ⟨rfl,yes.2⟩⟩

variable {T : Type} {p : T → Command S} {xs : List T}

theorem program {rel : Heap S → List T → Prop} {edge : Heap S → T → Heap S → Prop}
    (empty : ∀ h, rel h []) (more : ∀ {h a tail},
      rel h (a :: tail) ↔ ∃ t, edge h a t ∧ rel t tail)
    (one : ∀ {a h t}, Runs machine (p a) h () t ↔ edge h a t) :
    rel h xs ↔ ∃ t, Walk p h xs t := by
  induction xs generalizing h with
  | nil => exact ⟨fun _ => ⟨h,Flow.VM.execution_iff.mpr .done⟩,fun _ => empty h⟩
  | cons a tail ih =>
    rw [more]
    constructor
    · rintro ⟨u,head,rest⟩
      obtain ⟨t,tr⟩ := ih.mp rest
      exact ⟨_,Flow.VM.execution_iff.mpr (Flow.Series.cons.mpr
        ⟨_,one.mpr head,Flow.VM.execution_iff.mp tr⟩)⟩
    · rintro ⟨t,tr⟩
      obtain ⟨u,hit,last⟩ := Flow.Series.cons.mp (Flow.VM.execution_iff.mp tr)
      exact ⟨u,one.mp hit,ih.mpr ⟨t,Flow.VM.execution_iff.mpr last⟩⟩

end JsProof.JSCert.Registered.ProxyCommit
