import FlowClassStringGetterScope

/-! Resolve the declared receiver before conversion. For a normal
    return the trace supplies the exact sequence of skipped/selected
    getters and the primitive which was finally rendered. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGetter.GetterFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code OutcomeCode V allocate)
open Values (Datum)

def invoke (p : Program) (table : Table) : Code Trace :=
  .read fun h => match h.extra.read p.subject.name with
  | some (.object i) => fetch (StringForm.library.method p.name) fun m =>
    Flow.StringPlan.compile (methods table) (operations table) (m.plan (.object i) [])
  | _ => .blocked "missing string receiver"

def Invoked (p : Program) (r : Realm) (out : Trace) (z : World) :=
  ∃ i m, r.heap.extra.read p.subject.name = some (.object i) ∧
    StringForm.library.method p.name = some m ∧
    Strings.Executes (operations r.table) r.heap (m.plan (.object i) []) out ∧
    Strings.Effects (operations r.table) r.heap out.events out.result out.heap ∧
    ConversionPath r.table r.heap i m out ∧ out.heap = z

theorem conversionPath {table h i m out}
    (ran : Strings.Executes (operations table) h (Strings.Form.plan m (.object i) []) out) :
    ConversionPath table h i m out := by
  rcases out with ⟨result,t,log⟩
  intro d eq
  change result = _ at eq
  subst result
  exact returned ran.run

theorem invoke_iff {p} {r : Realm} {out z} :
    Runs machine (invoke p r.table) r.heap out z ↔ Invoked p r out z := by
  rw [invoke,Runs.read_iff]
  constructor
  · intro hit
    split at hit
    next i read =>
      cases found : StringForm.library.method p.name with
      | none => rw [found] at hit; cases hit
      | some m =>
        rw [found] at hit
        obtain ⟨ran,frame⟩ := (Flow.StringPlan.run_iff (models _)).mp hit
        exact ⟨i,m,read,found,ran,Strings.effects ran,conversionPath ran,frame⟩
    next => cases hit
  rintro ⟨i,m,read,found,ran,_,_,frame⟩
  rw [read]
  dsimp only
  rw [found]
  exact (Flow.StringPlan.run_iff (models _)).mpr ⟨ran,frame⟩

open StringScripts.StringFlow (assertResult assert_effect observed_iff)

def store (out : Trace) : Action → Code Unit
  | .assign name =>
    match out.result with
    | .normal d => .read fun h => insist (h.extra.binding name).isNone <|
      .write {h with extra.locals := ⟨name,.primitive d,false⟩ :: h.extra.locals} (.done ())
    | _ => .blocked "expected a normal return"
  | .typeError => assertResult out.result .typeError
  | .harness => assertResult out.result .harness

theorem store_iff {out a t} : Runs machine (store out a) out.heap () t ↔ Saved out t a := by
  cases a with
  | typeError =>
    rw [store,(assert_effect out .typeError).run,observed_iff]
    rfl
  | harness =>
    rw [store,(assert_effect out .harness).run,observed_iff]
    rfl
  | assign name =>
    constructor
    · intro run
      apply saved
      rw [store] at run
      rw [save]
      cases eq : out.result with
      | typeError | throwValue => rw [eq] at run; cases run
      | normal d =>
        rw [eq] at run
        dsimp only at run ⊢
        rw [Runs.read_iff] at run
        cases fresh : (out.heap.extra.binding name).isNone <;> rw [fresh] at run
        · cases run
        rw [insist,ite_eq_left rfl,Runs.write_iff] at run
        cases run
        rfl
    rintro ⟨d,eq,fresh,rfl,_⟩
    rw [store,eq]
    dsimp only
    rw [Runs.read_iff,fresh]
    exact .write .done

end JsProof.Test262.StringGetter.GetterFlow
