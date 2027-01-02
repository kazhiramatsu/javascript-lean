import JModelIteratorBudgetLoop

/-!
A single empty iterator and one optional coercion site survive all nested loops. Compare property reads in the client relation with the more restrictive lookup in the checker.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorBudget
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorPlan (Apply)
open Test262.IteratorLimits (Site Trial home)
open IteratorInputs (Atom)
open IteratorApply (dispatch dispatch_iff)
variable {a : Apply} {ms : List Apply} {p : Test262.IteratorLimits.Program}
  {site : Option Site} {s u z : IteratorApply.Env} {v : V} {q : Trial} {qs : List Trial}
theorem initial_iff :
    Ends (IteratorInputVM.create IteratorStream.listProto []) home (.object i) h ↔
      IteratorInputs.emptyIterator home = (.object i,h) := by
  rw [relation,Flow.Linear.runs_iff,IteratorInputVM.create_eq,Option.some.injEq]
  rfl

def WithSetup (p : Test262.IteratorLimits.Program)
    (body : Option Site → ObjectId → IteratorApply.Env → IteratorApply.Env → Prop) :=
  ∃ i h t site u z,
    Ends (IteratorInputVM.create IteratorStream.listProto []) home (.object i) h ∧
    Ends (IteratorDense.methods p.actions) h () t ∧ Ends (prepare p.hook) t site u ∧
    body site i ⟨u,none,[]⟩ z

def Original (p : Test262.IteratorLimits.Program) :=
  WithSetup p fun site i s z => Series.Path (group site i p) s p.actions z

theorem original_iff : Test262.IteratorLimits.Verified p ↔ Original p :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr initial_iff.symm (and_congr IteratorDense.methods_iff.symm
      (and_congr prepare_iff.symm looped))

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    Test262.IteratorLimits.Pass strict src ↔
      Accepted sys w Test262.IteratorLimits.lexAll Test262.IteratorLimits.parse strict src Original :=
  Series.file fun _ => original_iff

def Checked (p : Test262.IteratorLimits.Program) :=
  WithSetup p fun site i s z => Ends (schedule site i p p.actions) s () z

theorem check_iff : Checked p ↔ Test262.IteratorLimits.check p = true := by
  constructor
  · rintro ⟨i,h,t,site,u,z,start,methods,place,ran⟩
    rw [Test262.IteratorLimits.check,Test262.IteratorLimits.execute,initial_iff.mp start]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [IteratorDense.methods_checked.mp methods]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [prepare_iff.mp place]
    dsimp only
    rw [schedule_iff.mp ran]
    rfl
  · intro ok
    cases eq : Test262.IteratorLimits.execute p with
    | none => rw [Test262.IteratorLimits.check,eq] at ok; cases ok
    | some z =>
      unfold Test262.IteratorLimits.execute at eq
      cases setup : IteratorInputs.emptyIterator home with
      | mk v h =>
        rw [setup] at eq
        cases v with
        | object i =>
          obtain ⟨t,made,ran⟩ := Assign.bind_some_iff.mp eq
          exact ⟨i,h,t,_,_,z,initial_iff.mpr setup,IteratorDense.methods_checked.mpr made,
            prepare_iff.mpr rfl,schedule_iff.mpr ran⟩
        | _ => cases eq

theorem conservative (ok : Checked p) : Original p := by
  obtain ⟨i,h,t,site,u,z,start,methods,place,ran⟩ := ok
  exact ⟨i,h,t,site,u,z,start,methods,place,project_all ran⟩

def Exact (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith Test262.IteratorLimits.lexAll strict src ts ∧
    Test262.IteratorLimits.parse ts = some p ∧ Checked p

theorem exact_pass {strict : Bool} {src : String} (ok : Exact strict src) :
    Test262.IteratorLimits.Pass strict src := by
  obtain ⟨ts,p,lex,parse,ran⟩ := ok
  exact ⟨ts,p,lex,parse,original_iff.mpr (conservative ran)⟩

theorem replay {src header body : String} {ts : Test262.Runtime.Tokens}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : Test262.IteratorLimits.lexAll body = .ok ts)
    (parsed : Test262.IteratorLimits.parse ts = some p)
    (accepted : Test262.IteratorLimits.check p = true) (strict : Bool) :
    Exact strict (script strict src) :=
  ⟨ts,p,lexedWith Test262.IteratorLimits.lexAll joined comment lex strict,parsed,check_iff.mpr accepted⟩

end JsProof.JSCert.Registered.IteratorBudget
