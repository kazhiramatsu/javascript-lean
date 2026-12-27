import Test262ModuleLocalExec
import Test262ModuleResolve

/-!
Single-module evaluation, using the existing local export resolver.
The theorem refers to the unmodified source under the Module goal. It
does not add a Script directive or assume a filename convention.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleLocal
open Objects Objects.TopLevel

-- The exported name selects a binding. Its value is fetched when
-- observed, including after assignments following the export statement.
def exported (m : Modules.Record) (q : Modules.Query) (env : Env) : Option Objects.Value :=
  match Modules.named [] q m with
  | .answer (.found binding) => env.read .module (key binding.localName)
  | _ => none

theorem live_binding {m : Modules.Record} {q : Modules.Query} {x : String}
    (selected : Modules.named [] q m = .answer (.found ⟨q.owner,x⟩)) (env : Env) :
    exported m q env = env.read .module (key x) := by
  unfold exported
  rw [selected]

theorem assigned_export {m : Modules.Record} {q : Modules.Query} {x : String}
    (selected : Modules.named [] q m = .answer (.found ⟨q.owner,x⟩))
    (env : Env) (old value : Objects.Value) :
    let before := env.push (key x) ⟨some old,true⟩
    ∃ after, before.assign .module (key x) value = some after ∧
      exported m q before = some old ∧ exported m q after = some value := by
  refine ⟨_,assign_head ..,?_,?_⟩
  · rw [live_binding selected]
    exact read_head ..
  · rw [live_binding selected]
    exact read_head ..

def check (ss : Program) : Bool :=
  declared ss && ((instantiate initial ss).bind fun start => execute start ss).isSome

structure Success (ss : Program) (start last : Env) : Prop where
  valid : Modules.admissible (record ss) = true
  prepared : Instantiated initial ss start
  evaluated : Runs start ss last

theorem Success.untouched {ss start last} (ok : Success ss start last) :
    start.target = initial.target ∧ last.target = initial.target :=
  ⟨ok.prepared.unchanged,ok.evaluated.unchanged.trans ok.prepared.unchanged⟩

theorem success {ss} (ok : check ss = true) : ∃ start last, Success ss start last := by
  have both := Bool.and_eq_true _ _ |>.mp ok
  cases setup : instantiate initial ss with
  | none =>
    have test := both.2
    rw [setup] at test
    contradiction
  | some start =>
    cases final : execute start ss with
    | none =>
      have test := both.2
      rw [setup] at test
      change (execute start ss).isSome = true at test
      rw [final] at test
      contradiction
    | some last => exact ⟨start,last,both.1,instantiates setup,runs final⟩

def Pass (source : String) : Prop :=
  ∃ header body ts ss start last,
    source = header ++ body ∧ headerOK header = true ∧ lexAll body = .ok ts ∧
    parse ts = some ss ∧ Success ss start last ∧ last.target = initial.target

theorem pass {source header body : String} {ts : Tokens} {ss : Program}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some ss) (evaluation : check ss = true) :
    Pass source := by
  obtain ⟨start,last,ok⟩ := success evaluation
  exact ⟨header,body,ts,ss,start,last,bind,comment,lex,parsed,ok,ok.untouched.2⟩

end JsProof.Test262.ModuleLocal
