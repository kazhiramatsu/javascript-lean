import JModelPipeline
import Test262Module

/-!
The host for a negative module graph is the profile's exact import
operation. A failed link performs no module instructions. Evaluation
appends the trace actually produced, including await reactions, and
stops at the first throw. A normal exit is a separate result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleGraph
open Test262 Test262.Modules
open Flow (Plan System)
variable {W Q R : Type} {sys : System (List Event × W) Q R} {s t : W}
  {host : Host} {ops : List Modules.Op} {before after : List Event}
  {err : Option Runtime.Error} {db : Table} {entry : String} {status : Status}
  {files : List Modules.File} {expected : Expected}

def record (host : Host) : List Modules.Op → Plan (List Event × W) Q R (Option Runtime.Error)
  | [] => .done none
  | op :: rest =>
    match perform host op with
    | none => .blocked "unsupported module operation"
    | some ⟨events,reason⟩ => .read fun st =>
      .write (st.1 ++ events,st.2) (match reason with
        | none => record host rest
        | some e => .done (some e))

theorem record_exact :
    Flow.Runs sys (record host ops) (before,s) err (after,t) ↔
    ∃ events, Executes host ops ⟨events,err⟩ ∧ after = before ++ events ∧ s = t := by
  induction ops generalizing before with
  | nil =>
    constructor
    · intro run; cases run; exact ⟨[],.done,(List.append_nil _).symm,rfl⟩
    · rintro ⟨events,run,rfl,rfl⟩
      cases run; rw [List.append_nil]; exact .done
  | cons op rest ih =>
    rw [record]
    cases first : perform host op with
    | none =>
      constructor
      · intro run; cases run
      · rintro ⟨_,run,_⟩
        cases run with
        | stop bad | next bad _ => rw [first] at bad; cases bad
    | some result =>
      obtain ⟨log,_|e⟩ := result
      · rw [Flow.Runs.read_iff,Flow.Runs.write_iff]
        constructor
        · intro tail
          obtain ⟨more,run,eq,same⟩ := ih.mp tail
          exact ⟨log ++ more,.next first run,eq.trans (List.append_assoc _ _ _),same⟩
        · rintro ⟨events,run,eq,same⟩
          rw [←execute_iff,execute,first] at run
          cases result : execute host rest with
          | none => rw [result] at run; cases run
          | some later =>
            rw [result] at run
            obtain ⟨trace,error⟩ := later
            change some (Modules.Result.mk (log ++ trace) error) = _ at run
            cases run
            exact ih.mpr ⟨trace,execute_iff.mp result,eq.trans (List.append_assoc _ _ _).symm,same⟩
      · constructor
        · intro run
          rw [Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff] at run
          obtain ⟨rfl,eq⟩ := run
          cases eq
          exact ⟨log,.stop first,rfl,rfl⟩
        · rintro ⟨events,run,rfl,rfl⟩
          rw [←execute_iff,execute,first] at run
          cases run
          exact .read (.write .done)

def linked (db : Table) (entry : String) (status : Status) :
    Plan (List Event × W) Q R (Option Expected) :=
  if status.failure then .done (some .resolution) else
    match schedule db entry with
    | none => .blocked "unsupported module schedule"
    | some code =>
      (record (importModule db entry) code).bind fun result => .done (result.map Expected.runtime)

theorem failed_link (failure : status.failure = true) :
    Flow.Runs sys (linked db entry status) (before,s) (some .resolution) (before,s) ∧
    (∀ x u, Flow.Runs sys (linked db entry status) (before,s) x u →
      x = some .resolution ∧ u = (before,s)) ∧
    ∀ q v, ¬ Flow.Visits sys.expand (linked db entry status) (before,s) q v := by
  rw [linked,ite_eq_left failure]
  refine ⟨.done,?_,?_⟩
  · intro _ _ run; cases run; exact ⟨rfl,rfl⟩
  · intro _ _ visit; cases visit

theorem linked_iff :
    Outcome db entry expected ↔
    ∃ status after, Links db entry status ∧
      Flow.Runs sys (linked db entry status) (before,s) (some expected) (after,s) := by
  constructor
  · intro outcome
    cases outcome with
    | resolution link fail => exact ⟨_,before,link,(failed_link fail).1⟩
    | @runtime code trace e link order exec =>
      refine ⟨.ready,before ++ trace,link,?_⟩
      simp only [linked,Status.failure,Bool.false_eq_true,ite_false,order]
      exact Flow.Runs.bind_iff.mpr ⟨some e,(_,s),record_exact.mpr ⟨trace,exec,rfl,rfl⟩,.done⟩
  · rintro ⟨st,log,link,run⟩
    rw [linked] at run
    split at run
    next failed =>
      cases run
      exact .resolution link failed
    next ready =>
      have stReady : st = .ready := by cases st <;> first | rfl | exact False.elim (ready rfl)
      subst st
      cases order : schedule db entry with
      | none => rw [order] at run; cases run
      | some code =>
        rw [order] at run
        obtain ⟨_|e,⟨events,w⟩,first,last⟩ := Flow.Runs.bind_iff.mp run
        · cases last
        · cases last
          obtain ⟨trace,exec,_⟩ := record_exact.mp first
          exact .runtime link order exec

theorem graph_iff :
    Modules.Pass files expected ↔
      ∃ root rest db status after, files = root :: rest ∧ fileFormat root.name = some .javascript ∧
        table files = some db ∧ Links db root.name status ∧
        Flow.Runs sys (linked db root.name status) (before,s) (some expected) (after,s) := by
  constructor
  · rintro ⟨root,rest,db,eq,format,built,out⟩
    obtain ⟨status,events,link,run⟩ := (linked_iff (sys := sys) (before := before) (s := s)).mp out
    exact ⟨_,_,_,status,events,eq,format,built,link,run⟩
  · rintro ⟨root,rest,db,status,events,eq,format,built,link,run⟩
    exact ⟨_,_,_,eq,format,built,linked_iff.mpr ⟨_,_,link,run⟩⟩

end JsProof.JSCert.Registered.ModuleGraph
