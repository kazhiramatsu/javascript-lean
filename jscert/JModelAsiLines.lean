import JModelAsiDeclarations

/-!
A declaration yields an empty value. Assignments and standalone
expressions supply a new one. A comparison first evaluates the left
operand, then the right operand on the updated store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.AsiCall
open Test262 Test262.Asi.Call
open GeneratorMeta (V num key)
open Flow (Plan)
variable {s t : Memory} {value : Option V} {l : Line}

def compare (left right : Term) : Task (Option V) :=
  (ask left []).bind fun a => (ask right []).bind fun b =>
    guard (ObjectBox.strict a b) (.done (some .undef))

def line : Line → Task (Option V)
  | .define _ _ => .done none
  | .vars xs _ => (initializers xs).bind fun _ => .done none
  | .assign name rhs _ => (assign name rhs).bind fun v => .done (some v)
  | .expr e _ => (ask e []).bind fun v => .done (some v)
  | .compare a b _ _ => compare a b

theorem executes : Flow.Runs machine (line l) s value t ↔ Executes l s value t := by
  constructor
  · intro ok
    cases l with
    | define =>
      cases ok
      exact .defined
    | vars xs =>
      obtain ⟨⟨⟩,_,inits,done⟩ := Flow.Runs.bind_iff.mp ok
      cases done
      exact .bound (initialized.mp inits)
    | assign x e =>
      obtain ⟨v,u,step,done⟩ := Flow.Runs.bind_iff.mp ok
      cases done
      obtain ⟨has,u,hit,rfl⟩ := written.mp step
      exact .wrote has hit
    | expr e =>
      obtain ⟨v,_,step,done⟩ := Flow.Runs.bind_iff.mp ok
      cases done
      exact .value (evaluated.mp step)
    | compare a b =>
      obtain ⟨x,u,left,rest⟩ := Flow.Runs.bind_iff.mp ok
      obtain ⟨y,w,right,post⟩ := Flow.Runs.bind_iff.mp rest
      obtain ⟨eq,done⟩ := guarded.mp post
      cases done
      exact .checked (evaluated.mp left) (evaluated.mp right) eq
  · intro ok
    cases ok with
    | defined => exact .done
    | bound decl => exact Flow.Runs.bind_iff.mpr ⟨_,_,initialized.mpr decl,.done⟩
    | wrote has hit =>
      exact Flow.Runs.bind_iff.mpr ⟨_,_,written.mpr ⟨has,_,hit,rfl⟩,.done⟩
    | value run => exact Flow.Runs.bind_iff.mpr ⟨_,_,evaluated.mpr run,.done⟩
    | checked a b eq =>
      exact Flow.Runs.bind_iff.mpr ⟨_,_,evaluated.mpr a,Flow.Runs.bind_iff.mpr
          ⟨_,_,evaluated.mpr b,guarded.mpr ⟨eq,.done⟩⟩⟩

def block : Script → Option V → Task (Option V)
  | [],old => .done old
  | l::ls,old => (line l).bind fun value => block ls (value.orElse fun _ => old)

abbrev Trace (lines : Script) (old : Option V) (s : Memory) (value : Option V) (t : Memory) :=
  Flow.VM.Trace expand (Flow.VM.start (block lines old) s) (Flow.VM.start (.done value) t)

theorem trace_iff {ls : Script} {old : Option V} :
    Trace ls old s value t ↔ Asi.Call.Runs ls (old,s) (value,t) := by
  rw [Trace,Flow.VM.execution_iff]
  induction ls generalizing old s with
  | nil =>
    constructor <;> intro h
    · cases h
      exact .nil
    · cases h
      exact .done
  | cons l ls ih =>
    rw [block,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨v,u,first,rest⟩
      exact .cons (executes.mp first) (ih.mp rest)
    · intro ok
      cases ok with
      | cons first rest => exact ⟨_,_,executes.mpr first,ih.mpr rest⟩

end JsProof.JSCert.Registered.AsiCall
