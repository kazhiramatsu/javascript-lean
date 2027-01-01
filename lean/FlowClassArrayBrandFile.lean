import FlowClassArrayBrandStep

/-! Script traces include proxy creation and revocation. A valid revoked
    handle leads directly to a TypeError before any handler lookup. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IsArrayScripts.BrandFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

def Path (s : State) (ss : List Statement) (t : State) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command ss) s)
    (Flow.VM.start (.done ()) t)

theorem append {s xs ys t} :
    Path s (xs ++ ys) t ↔ ∃ mid, Path s xs mid ∧ Path mid ys t :=
  Flow.Series.trace_append

theorem path_iff {s ss t} : Path s ss t ↔ Sequence s ss t :=
  (Flow.Linear.Commands.series_trace (walk := execute) command_effect
    (fun _ => rfl) (fun _ _ _ => rfl) ss).trans (execute_iff s ss t)

theorem revoked_handle {s : State} {p o} (found : s.handle = some p)
    (node : s.realm.node p = some o) (plain : ArrayScripts.isArray s.realm p = false) :
    Path s [.revoke,.throws .handleProxy] (revoke s p) := by
  have hit : Runs machine (examine (.object p)) (revoke s p) .typeError (revoke s p) := by
    apply examine_iff.mpr
    refine ⟨?_,rfl⟩
    change Arrays.isArray (brands (revoke s p)) s.realm (.object p) = some (.typeError,s.realm)
    rw [Arrays.isArray,Arrays.classify]
    have bound := Heap.node_lt node
    cases eq : s.realm.nodes.length with
    | zero =>
      rw [eq] at bound
      exact False.elim (Nat.not_lt_zero _ bound)
    | succ n =>
      rw [Arrays.inspect,node]
      change Option.map _ (if ArrayScripts.isArray s.realm p then _ else _) = _
      rw [plain]
      dsimp only [brands]
      rw [revoked]
      rfl
  have inputProxy : Runs machine (input .handleProxy) (revoke s p) (.object p) (revoke s p) := by
    rw [Flow.Linear.runs_iff,input_effect,Input.eval,
      show (revoke s p).handle = some p from found]
    rfl
  apply path_iff.mpr
  refine .next (next := revoke s p) ?_ (.next ?_ .done)
  · change step s .revoke = some (revoke s p)
    rw [step,found]
    rfl
  · exact observed.mp (observed_steps.mpr ⟨_,inputProxy,hit⟩)

def Checked (ss : List Statement) : Prop :=
  (∃ m, Constructors.Binds (Properties.standard "Array") ["Array","isArray"] m) ∧
    ss.any observes = true ∧ ∃ t, Path initial ss t

theorem checked_iff {ss} : Checked ss ↔ Completes ss := by
  constructor
  · rintro ⟨intrinsic,ok,t,ran⟩
    exact ⟨intrinsic,ok,t,path_iff.mp ran⟩
  · rintro ⟨intrinsic,ok,t,ran⟩
    exact ⟨intrinsic,ok,t,path_iff.mpr ran⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts ss, LexedWith lexAll strict effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧ Checked ss

theorem pass_iff {strict effective} : Pass strict effective ↔ IsArrayScripts.Pass strict effective :=
  ⟨fun ⟨ts,ss,lexed,parsed,ne,ok⟩ => ⟨ts,ss,lexed,parsed,ne,checked_iff.mp ok⟩,
    fun ⟨ts,ss,lexed,parsed,ne,ok⟩ => ⟨ts,ss,lexed,parsed,ne,checked_iff.mpr ok⟩⟩

end JsProof.Test262.IsArrayScripts.BrandFlow
