import Test262ModuleJobsProof

/-!
Certification of top-level awaits that compete with a promise chain or
re-read a slot updated by a promise reaction. The successful trace must
record the observation in the job where the assertion runs.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJobs
open Values

open Objects
open ModuleAsync (World Accepted Delivered accepted_iff finished finish)

-- Keep evidence of the states at the boundaries between the synchronous
-- segment, the final continuation and the host drain.
inductive Executed : Program → World → Prop where
  | race {p : Race} {s t} : launch p = some s → Actions s p.body t → Executed (.race p) t
  | loop {p : Replacement} {s trace u t} :
      seed p = some s → Loop p.slot s trace u →
      p.comparisons.all (matchesLog u.log) = true →
      observe p.comparisons u = some t →
      t.log = u.log → t.reports = false :: u.reports → Executed (.loop p) t

theorem executed {p t} (ok : before p = some t) : Executed p t := by
  cases p with
  | race r =>
    obtain ⟨s,start,steps⟩ := Assign.bind_some_iff.mp ok
    exact .race start (actions steps)
  | loop r =>
    obtain ⟨s,start,run⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨trace,u⟩,steps,checks⟩ := Assign.bind_some_iff.mp run
    obtain ⟨all,log,report⟩ := observations checks
    exact .loop start (iterated steps) all checks log report

def Witness : Program → World → Prop
  | .race p, t => t.compared = [p.expected.map Datum.text] ∧ t.assertions = 1
  | .loop p, t => t.assertions = p.comparisons.length

theorem witnessed {p t} (ok : observed p t = true) : Witness p t := by
  cases p with
  | race _ =>
    obtain ⟨array,count⟩ := (Bool.and_eq_true _ _).mp ok
    exact ⟨of_decide_eq_true array,of_decide_eq_true count⟩
  | loop r =>
    change t.assertions = r.comparisons.length
    exact of_decide_eq_true ok

structure Success (helper : Bool) (p : Program) (s last : World) : Prop where
  harness : p.helper = helper
  run : Executed p s
  delivery : Delivered s last
  host : Accepted last
  evidence : Witness p last

theorem success {helper p} (h : check helper p = true) :
    ∃ s last, Success helper p s last := by
  obtain ⟨cap,done⟩ := (Bool.and_eq_true _ _).mp h
  cases eq : result p with
  | none => rw [eq] at done; contradiction
  | some last =>
    rw [eq] at done
    obtain ⟨accepted,seen⟩ := (Bool.and_eq_true _ _).mp done
    obtain ⟨s,ran,drained⟩ := Assign.bind_some_iff.mp eq
    exact ⟨s,last,eq_of_beq cap,executed ran,finished drained,
      (accepted_iff last).mp accepted,witnessed seen⟩

theorem Success.exit {r s last} (ok : Success false (.loop r) s last) :
    ∃ initial, ∃ (earlier : List Nat) (id : Nat) (final : World),
      seed r = some initial ∧
      Loop r.slot initial (earlier.map (fun i : Nat => (i,true)) ++ [(id,false)]) final ∧
      r.comparisons.all (matchesLog s.log) = true := by
  cases ok.run with
  | @loop _ initial trace final _ seeded steps checks _ log _ =>
    obtain ⟨xs,id,eq⟩ := steps.exits
    subst trace
    exact ⟨initial,xs,id,final,seeded,steps,by rw [log]; exact checks⟩

theorem Success.comparison {r s last} (ok : Success true (.race r) s last) :
    last.compared = [r.expected.map Datum.text] ∧
    last.failures = 0 ∧ last.reports = [false] :=
  ⟨ok.evidence.1,ok.host.observed,ok.host.reported⟩

def Pass (helper : Bool) (source : String) : Prop :=
  ∃ header body ts p s last, source = header ++ body ∧ headerOK header = true ∧
    lexAll body = .ok ts ∧ ModuleAsync.Read.Scanned false (bytes body) ts ∧
    parse ts = some p ∧ Success helper p s last

theorem pass {helper : Bool} {source header body : String} {ts : Tokens} {p : Program}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (evaluation : check helper p = true) : Pass helper source := by
  obtain ⟨s,last,ok⟩ := success evaluation
  exact ⟨header,body,ts,p,s,last,bind,comment,lex,ModuleAsync.full_source lex,parsed,ok⟩

end JsProof.Test262.ModuleJobs
