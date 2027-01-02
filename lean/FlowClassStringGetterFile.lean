import FlowClassStringGetterCall

/-! Counters are observed from the action's final heap, including
    the heap returned by a throwing conversion. The table survives
    conversion, result binding, and every subsequent assertion. -/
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

def body (p : Program) (table : Table) : Code Unit :=
  (invoke p table).bind fun out =>
    (store out p.action).bind fun _ => commands (reads p)

def program (p : Program) : Script Unit :=
  (setup p.subject).bind fun _ => .read fun r => world.embed (body p r.table)

def TraceOf (p : Program) (t : World) :=
  ∃ table, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) boot)
    (Flow.VM.start (.done ()) ⟨t,table⟩)

theorem trace_iff {p t} : TraceOf p t ↔ Evaluation p t := by
  constructor
  · rintro ⟨table,trace⟩
    obtain ⟨_,r,beginning,call⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨u,run,eq⟩ := world.frame.mp (Runs.read_iff.mp call)
    have last : u = t := congrArg Realm.heap eq
    subst u
    obtain ⟨out,z,seen,rest⟩ := Runs.bind_iff.mp run
    obtain ⟨i,m,read,found,steps,history,path,rfl⟩ := (invoke_iff (r := r)).mp seen
    obtain ⟨_,post,saved,assertions⟩ := Runs.bind_iff.mp rest
    exact ⟨r,i,m,out,post,setup_iff.mp beginning,read,found,steps,history,path,
      store_iff.mp saved,commands_iff.mp assertions⟩
  rintro ⟨r,i,m,out,post,start,read,found,steps,history,path,saved,assertions⟩
  refine ⟨r.table,Flow.VM.execution_iff.mpr ?_⟩
  exact .bind (setup_iff.mpr start) (.read (world.frame.mpr ⟨t,
    .bind ((invoke_iff (r := r)).mpr ⟨i,m,read,found,steps,history,path,rfl⟩)
      (.bind (store_iff.mpr saved) (commands_iff.mpr assertions)),rfl⟩))

def Complete (p : Program) := StringForm.library.Specified ∧ ∃ t, TraceOf p t

theorem complete_iff {p} : Complete p ↔ Verified p :=
  and_congr_right (fun _ => exists_congr (fun _ => trace_iff))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringGetter.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringGetter.GetterFlow
