import FlowClassStringSplitLookup
import Test262StringMethodLoan
import Test262StringCallScripts

/-! Shared evaluation of method references, including primitives
    with unboxed receivers. Capture the destination reference first,
    then read the source, then assign the resolved method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMethodLoan.LoanFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch machine expectTrue Confirms)
open StringCalls (Input Target origin remember)
open StringCalls.ArgumentFlow (input input_effect)
open StringScripts (World)
open StringScripts.StringFlow (Code V fire fires)
open StringSplit.SplitFlow (load load_effect)

theorem lookup_effect (m : Site) (v h) :
    effect (load v m.key) h = m.lookup h v := load_effect v m.key h

theorem resolved_iff {m : Site} {h v t} :
    Runs machine (load v m.key) h (.normal m.value) t ↔ Resolved m h v t := by
  rw [Flow.Linear.runs_iff,lookup_effect]
  refine ⟨resolved,?_⟩
  intro ok
  cases ok with
  | object read => exact Objects.get_iff.mp read
  | primitive box read =>
    cases v with
    | object => cases box
    | symbol | primitive =>
      dsimp only [Site.lookup]
      rw [box]
      exact Objects.get_iff.mp read

def resolve (m : Site) (v : V) : Code Unit :=
  (load v m.key).bind fun out => expectTrue (decide (out = .normal m.value))

theorem resolve_iff {m h v t} :
    Runs machine (resolve m v) h () t ↔ Resolved m h v t := by
  rw [resolve,Runs.bind_iff,← resolved_iff]
  constructor
  · rintro ⟨_,_,run,checked⟩
    obtain ⟨same,eq⟩ := (Confirms.test ..).run.mp checked
    rw [eq,← of_decide_eq_true same]
    exact run
  intro run
  exact ⟨_,_,run,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def install (m : Site) (i : ObjectId) : Code Unit :=
  (resolve m (.object origin)).bind fun _ =>
  (Flow.OrdinaryAccess.set fire i m.key m.value (.object i) 3).bind fun out =>
    expectTrue (decide (out = .normal true))

def borrow (m : Site) (dest : Target) : Code Unit :=
  .read fun h => fetch (dest.base h) (install m)

theorem borrow_iff {m dest h t} :
    Runs machine (borrow m dest) h () t ↔ Transferred m h dest t := by
  rw [borrow,Runs.read_iff]
  constructor
  · intro ran
    cases hit : dest.base h with
    | none => rw [hit] at ran; cases ran
    | some i =>
      rw [hit] at ran
      obtain ⟨_,u,found,rest⟩ := Runs.bind_iff.mp ran
      have read := resolved_iff.mpr (resolve_iff.mp found)
      rw [Flow.Linear.runs_iff,lookup_effect] at read
      obtain ⟨_,_,set,checked⟩ := Runs.bind_iff.mp rest
      obtain ⟨same,eq⟩ := (Confirms.test ..).run.mp checked
      rw [of_decide_eq_true same] at set
      rw [eq]
      exact ⟨i,u,hit,Objects.get_iff.mpr read,
        Objects.set_iff.mpr ((Flow.OrdinaryAccess.set_iff fires ..).mp set)⟩
  rintro ⟨i,u,base,read,wrote⟩
  rw [base]
  exact .bind (resolve_iff.mpr (.object read)) (.bind
    ((Flow.OrdinaryAccess.set_iff fires ..).mpr (Objects.set_iff.mp wrote))
    ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩))

def register (name : String) (x : Input) : Code Unit :=
  (input x).bind fun v => .read fun h => .write (remember name v h) (.done ())

theorem register_iff {name x h t} :
    Runs machine (register name x) h () t ↔ ∃ v u, x.eval h = some (v,u) ∧ remember name v u = t := by
  rw [register,Flow.Linear.joined]
  constructor
  · rintro ⟨v,u,first,last⟩
    rw [input_effect] at first
    rw [Runs.read_iff,Runs.write_iff] at last
    cases last
    exact ⟨v,u,first,rfl⟩
  rintro ⟨v,u,first,rfl⟩
  exact ⟨v,u,(input_effect ..).trans first,.read (.write .done)⟩

end JsProof.Test262.StringMethodLoan.LoanFlow
