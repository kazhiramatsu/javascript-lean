import Test262SmClassMembersLoop

/-!
Both modes use strict method bodies. Class identity, descriptor objects and the two arrays are threaded through the successful script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassMembers
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration

def execute : Program → Option Store
  | .names d qs => do
    let s ← define named.2 "TestClass" d
    inspect s.heap qs
  | .prototypes d a b => do
    let s ← define start "TestClass" d
    let (.normal (.object x),u) ← FunctionNew.Base.construct deny FunctionNew.noop 0 15 1 s.heap | none
    let t ← exercise u x a
    exercise t x b

def Executes : Program → Store → Prop
  | .names d qs,z => ∃ s, Defined named.2 "TestClass" d s ∧ Inspected s.heap qs z
  | .prototypes d a b,z => ∃ s x u t, Defined start "TestClass" d s ∧
      FunctionNew.Base.Constructed deny FunctionNew.noop 0 15 1 s.heap (.normal (.object x),u) ∧
      Exercised u x a t ∧ Exercised t x b z

theorem execute_iff {p z} : execute p = some z ↔ Executes p z := by
  cases p with
  | names d qs =>
    constructor
    · intro ok
      obtain ⟨_,run,done⟩ := unpack ok
      exact ⟨_,define_iff.mp run,inspect_iff.mp done⟩
    · rintro ⟨_,defs,seen⟩
      exact repack (define_iff.mpr defs) (inspect_iff.mpr seen)
  | prototypes d a b =>
    constructor
    · intro ok
      obtain ⟨_,run,rest⟩ := unpack ok
      obtain ⟨⟨out,_⟩,enter,next⟩ := unpack rest
      cases out with
      | normal v =>
        cases v with
        | object i =>
          obtain ⟨_,first,second⟩ := unpack next
          exact ⟨_,i,_,_,define_iff.mp run,FunctionNew.Base.construct_iff.mp enter,
            exercise_iff.mp first,exercise_iff.mp second⟩
        | _ => cases next
      | _ => cases next
    · rintro ⟨_,_,_,_,defs,enter,first,second⟩
      exact repack (define_iff.mpr defs) (repack (FunctionNew.Base.construct_iff.mpr enter)
        (repack (exercise_iff.mpr first) (exercise_iff.mpr second)))

theorem Executes.unique {p s t} (a : Executes p s) (b : Executes p t) : s = t :=
  Option.some.inj ((execute_iff.mpr a).symm.trans (execute_iff.mpr b))

def approved (p : Program) := (execute p).isSome
def Runs (p : Program) := ∃ z, Executes p z

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · unfold approved
    cases ran : execute p with
    | none => intro ok; cases ok
    | some z => exact fun _ => ⟨z,execute_iff.mp ran⟩
  · rintro ⟨z,done⟩
    unfold approved
    rw [execute_iff.mpr done]
    rfl

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmClassMembers
