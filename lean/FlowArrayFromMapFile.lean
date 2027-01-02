import FlowArrayFromMapTrial

/-! Run the optional second copy on the state left by the first. Only the
two new iterator results and the current and next bindings are reset.
The parser's strictness also controls each callback receiver. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMapComposition
open Flow.Linear (Code effect machine fetch require sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open IteratorMap
open GeneratorMeta (V)
variable {p : IteratorMap.Program} {m : Bool} {b : Body} {h t : Memory} {xs : List Check}
  {i : ObjectId} {v w : V}

open DataViewFlow (Trace)

def restart : Code Memory Unit :=
  .read fun h =>
    let (i,t) := h.allocate (item false)
    .write t <| .read fun mid =>
      let (j,u) := mid.allocate (item true)
      .write {u with extra := {u.extra with current := i,next := j}} (.done ())

theorem restart_iff :
    Runs machine restart h () t ↔ reset h = t := by
  rw [Flow.Linear.runs_iff]
  change some ((),reset h) = some ((),t) ↔ _
  rw [Option.some.injEq,Prod.mk.injEq,and_iff_right rfl]

def execute (m : Bool) (p : IteratorMap.Program) : Code Memory Unit :=
  (trial m p.body p.assertions).bind fun _ =>
  match p.second with
  | none => .done ()
  | some checks => restart.bind fun _ => trial m p.body checks

theorem execute_iff :
    Trace (execute m p) (initial p.body) () t ↔ Passed p m t := by
  rw [Trace,Flow.VM.execution_iff,execute,Runs.bind_iff,Passed]
  constructor
  · rintro ⟨⟨⟩,mid,first,next⟩
    refine ⟨mid,trial_iff.mp first,?_⟩
    cases option : p.second with
    | none => rw [option] at next; cases next; rfl
    | some checks =>
      rw [option] at next
      obtain ⟨⟨⟩,u,prep,second⟩ := Runs.bind_iff.mp next
      cases restart_iff.mp prep
      exact trial_iff.mp second
  · rintro ⟨mid,first,next⟩
    refine ⟨(),mid,trial_iff.mpr first,?_⟩
    cases option : p.second with
    | none => rw [option] at next; cases next; exact .done
    | some checks =>
      rw [option] at next
      exact Runs.bind_iff.mpr ⟨(),_,restart_iff.mpr rfl,trial_iff.mpr next⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    Trace (execute strict p) (initial p.body) () t

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ IteratorMap.Pass strict effective :=
  ⟨fun ⟨ts,p,t,l,r,x⟩ => ⟨ts,p,t,l,r,execute_iff.mp x⟩,
    fun ⟨ts,p,t,l,r,x⟩ => ⟨ts,p,t,l,r,execute_iff.mpr x⟩⟩

theorem pass {src header body : String} {ts : Tokens} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) :=
  pass_iff.mpr (IteratorMap.pass bind comment lex read checked)

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (IteratorMap.passBoth bind comment lex read checked mode)

end JsProof.Test262.IteratorMapComposition
