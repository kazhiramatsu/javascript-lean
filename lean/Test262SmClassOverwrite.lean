import Test262SmClassOverwriteRead
import Test262SmClassOverwriteDispatch

/-!
Successful scripts preserve all allocations across the block boundary. Only the explicit result reset changes the counter between the two lexical families.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassOverwrite
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)
open SmClassMembers (Closure)


def drive (h : World) : List Action → Option World
  | [] => some h
  | q::qs => do drive (← step h q) qs

inductive Drove : World → List Action → World → Prop
  | nil : Drove h [] h
  | next : Step h q t → Drove t qs z → Drove h (q::qs) z

theorem drive_iff {h qs z} : drive h qs = some z ↔ Drove h qs z := by
  constructor
  · induction qs generalizing h with
    | nil => intro ok;cases ok;exact .nil
    | cons q qs ih =>
      intro ok
      obtain ⟨_,one,rest⟩ := unpack ok
      exact .next (step_iff.mp one) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next run _ ih => exact repack (step_iff.mpr run) ih

theorem Step.checked {h q t} (ok : Step h q t) : Matches t q.expected := by
  obtain ⟨_,_,_,_,_,_,_,_,_,checked⟩ := ok
  exact checked

def execute (p : Program) : Option World := do
  let t ← drive (reset start p.declaration.seed) p.declaration.steps
  drive (reset t p.expression.seed) p.expression.steps

def Runs (p : Program) :=
  ∃ t z, Drove (reset start p.declaration.seed) p.declaration.steps t ∧
    Drove (reset t p.expression.seed) p.expression.steps z

def approved (p : Program) := (execute p).isSome

theorem completed {p z} : execute p = some z ↔
    ∃ t, Drove (reset start p.declaration.seed) p.declaration.steps t ∧
      Drove (reset t p.expression.seed) p.expression.steps z := by
  constructor
  · intro ok
    obtain ⟨t,a,b⟩ := unpack ok
    exact ⟨t,drive_iff.mp a,drive_iff.mp b⟩
  · rintro ⟨_,a,b⟩;exact repack (drive_iff.mpr a) (drive_iff.mpr b)

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · unfold approved
    cases ran : execute p with
    | none => intro ok;cases ok
    | some z =>
      obtain ⟨t,a,b⟩ := completed.mp ran
      exact fun _ => ⟨t,z,a,b⟩
  · rintro ⟨t,z,a,b⟩
    unfold approved
    rw [completed.mpr ⟨t,a,b⟩]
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

end JsProof.Test262.SmClassOverwrite
