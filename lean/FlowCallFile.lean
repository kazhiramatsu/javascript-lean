import FlowCallSeries

/-! Check all failure probes and all four positive blocks with the
script's own target, lexical mode, argument list and receiver. The
comparison is an equivalence with the executable acceptance predicate. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardComposition
open Objects.FunctionDispatch (Invoke)
open FunctionCallVectors
open DescriptorScripts (Store)
open Objects.FunctionSurface (V)
open Flow.Observation (exit record)
open Flow.LocalRealm (isolated modify)

def Throws (v : V) : Prop :=
  Flow.VM.Trace (Flow.Forward.Profile.expand callIntrinsic)
    (Flow.VM.start (forward v (.apply .undef)) realm)
    (Flow.VM.start (.done (.error .typeError)) realm)

theorem throws_iff {v : V} : Throws v ↔ ThrowsAt v :=
  Flow.Forward.Profile.run_iff (out := .typeError)

theorem rejected_iff {v : V} : Throws v ↔ rejected v = true := by
  rw [throws_iff]
  refine ⟨?_,denied⟩
  intro bad
  cases v with
  | object i =>
    change Objects.FunctionDispatch.run enabled noList emptyBody realm .undef (.call []) (.object i) =
      some (.typeError,realm) at bad
    rw [Objects.FunctionDispatch.run] at bad
    rw [rejected]
    cases on : enabled realm i with
    | false => rfl
    | true => rw [on] at bad; cases bad
  | _ => rfl

theorem all_iff {A : Type} {xs : List A} {f : A → Bool} {P : A → Prop}
    (ok : ∀ x, P x ↔ f x = true) :
    (∀ x ∈ xs, P x) ↔ xs.all f = true := by
  induction xs with
  | nil => exact ⟨fun _ => rfl,fun _ _ bad => by cases bad⟩
  | cons x xs ih =>
    change _ ↔ (f x && xs.all f) = true
    rw [Bool.and_eq_true,← ih,← ok x]
    constructor
    · exact fun h => ⟨h _ (.head _),fun _ mem => h _ (.tail _ mem)⟩
    · rintro ⟨a,b⟩ y mem
      cases mem with
      | head => exact a
      | tail _ mem => exact b _ mem

theorem exists_iff {A : Type} {r : Option A} :
    r.isSome = true ↔ ∃ t, r = some t := by
  cases r with
  | none => exact ⟨fun bad => (by cases bad),fun ⟨_,bad⟩ => by cases bad⟩
  | some t => exact ⟨fun _ => ⟨t,rfl⟩,fun _ => rfl⟩

def Accepted (p : FunctionCallVectors.Program) (t : Saved) : Prop :=
  same (Objects.FunctionSurface.num 1) (Objects.FunctionSurface.num p.arity) = true ∧
  p.failures.length ≤ Objects.Arrays.maxLength ∧ (∀ x ∈ p.failures, Throws x) ∧ Completed p t

variable {p : FunctionCallVectors.Program}

theorem check_iff : (∃ t, Accepted p t) ↔ FunctionCallVectors.check p = true := by
  rw [FunctionCallVectors.check,forEach,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,← all_iff (fun _ => rejected_iff)]
  constructor
  · rintro ⟨t,a,b,c,done⟩
    exact ⟨⟨a,b,c⟩,exists_iff.mpr ⟨_,completed_iff.mp done⟩⟩
  · rintro ⟨⟨a,b,c⟩,ok⟩
    obtain ⟨t,eq⟩ := exists_iff.mp ok
    exact ⟨t,a,b,c,completed_iff.mpr eq⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p t, strict = false ∧ LexedWith FunctionCallVectors.lexAll strict src ts ∧
    FunctionCallVectors.parse ts = some p ∧ Accepted p t

theorem sound {strict src} (ok : Pass strict src) : FunctionCallVectors.Pass strict src := by
  obtain ⟨ts,p,t,mode,lex,parsed,ran⟩ := ok
  exact ⟨ts,p,mode,lex,parsed,FunctionCallVectors.verified (check_iff.mp ⟨t,ran⟩)⟩

theorem pass {src header body : String} {ts : Runtime.Tokens}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : FunctionCallVectors.lexAll body = .ok ts)
    (parsed : FunctionCallVectors.parse ts = some p)
    (ok : FunctionCallVectors.check p = true) : Pass false (script false src) := by
  obtain ⟨t,ran⟩ := check_iff.mpr ok
  exact ⟨ts,p,t,rfl,lexedWith _ joined comment lex false,parsed,ran⟩

end JsProof.Test262.ForwardComposition
