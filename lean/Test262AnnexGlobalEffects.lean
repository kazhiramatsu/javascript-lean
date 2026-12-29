import Test262AnnexGlobalRun

/-!
The final descriptor follows from the checked helper runs and the actual publication. Separate the Script completion boundary. The last helper supplies true regardless of the discarded middle host result. A final publication instead exposes a distinction between payload policies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexGlobal
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Literal Block Form Reader enter get invoke)
open AnnexProperty (Initial self view expectation afterProbe allowed permit)
open AnnexOverwrite (Flags realm globalId)

def finalSlot (k : Initial) : Option Objects.Descriptor :=
  if (flags k).configurable then none else some ((flags k).data fn)

def called : Initial → Bool
  | .hidden => true
  | _ => false

structure Effects (p : Program) (s t u v out : State) : Prop where
  first : p.expected.value = p.initial.value
  ready : Prepared p.initial p.block.form s u
  restored : t = s
  descriptor : v.globals.own (key "f") = some ((flags p.initial).data fn)
  callable : invoke v fn = some p.block.result.value
  comparison : p.last.map Literal.value =
    if called p.initial then some p.block.result.value else none
  terminal : out.globals.own (key "f") = finalSlot p.initial
  other : out.globals.own (key "_f") = alternate p.block.form
  reference : clean v ∧ clean out

theorem Steps.effects (done : Steps p s t u v out) : Effects p s t u v out := by
  have prepared := done.prepared
  obtain ⟨id,getFn,returns⟩ := done.publication.callable prepared
  obtain ⟨bound,alternate,slot⟩ := done.publication.attributes prepared
  rw [id] at slot
  refine ⟨done.expected,prepared,done.restored,slot,returns,?_,?_,?_,bound,?_⟩
  · cases done.last with
    | direct initial no | locked initial no => rw [initial,no];rfl
    | hidden initial yes read call =>
      cases getFn.symm.trans read
      have same := Option.some.inj (call.symm.trans returns)
      rw [initial,yes,Option.map_some,same];rfl
  · cases done.last with
    | direct initial _ => rw [initial] at slot ⊢;exact slot
    | locked initial _ _ check =>
      rw [check.fixed rfl]
      rw [initial] at slot ⊢
      exact slot
    | hidden initial _ _ _ check =>
      rw [initial];exact (check.removed rfl).1
  · cases done.last with
    | direct => exact alternate
    | locked _ _ _ check | hidden _ _ _ _ check =>
      exact (check.other (by decide : key "_f" ≠ key "f")).trans alternate
  · cases done.last with
    | direct => exact bound
    | locked _ _ _ check | hidden _ _ _ _ check => exact check.after

def truth : V := .primitive (.flag true)

/-- Every host Script shares the current realm. Its completion is
discarded if a later host call supplies a concrete result. -/
def reported (k : Initial) (form : Form) (payload : Option V) : V :=
  let prior : V := if k.prior then .undef else truth
  let middle := match form with
    | .block => payload.getD prior
    | _ => payload.getD .undef
  if k.prior then truth else middle

theorem insensitive {k : Initial} (nested : k.prior = true) (form : Form) (payload : Option V) :
    reported k form payload = truth := by unfold reported; rw [nested];rfl

theorem reported_empty (form : Form) : reported .fresh form none =
    (match form with | .block => truth | _ => Objects.Value.undef) := by
  cases form <;> rfl

theorem reported_assignment (form : Form) : reported .fresh form (some fn) = fn := by
  cases form <;> rfl

theorem reported_diff (form : Form) :
    reported .fresh form (some fn) ≠ reported .fresh form none := by
  rw [reported_assignment,reported_empty]
  cases form <;> decide

theorem Effects.fresh (e : Effects p s t u v out) (h : p.initial = .fresh) :
    get out .global .f = some fn ∧
    reported p.initial p.block.form (some fn) = fn ∧
    reported p.initial p.block.form (some fn) ≠ reported p.initial p.block.form none := by
  have slot := e.terminal
  rw [h] at slot ⊢
  exact ⟨repack slot rfl,reported_assignment _,reported_diff _⟩

end JsProof.Test262.AnnexGlobal
