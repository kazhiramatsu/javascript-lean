import Test262SmGeneratorRuntimeDynamic

/-!
Fresh dynamic functions are discarded after each assertion. The syntax-error heap is threaded in evaluation order, preserving all previously allocated errors. A malformed ordinary wrapper never contributes an expected generator SyntaxError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorRuntime
open Objects
open Values (Text Number)
open GeneratorMeta (V key num str flag ascii unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight finish textToken numberToken)
open SmGeneratorSyntax (directive rescan Recovered recovered)

inductive Event where
  | create (construct : Bool) (args : List Text) (instanceOf : Bool)
  | showText (args : List Text) (answer : Text)
  | raises (s : Text)
  deriving Repr, Lean.ToExpr

def Event.arguments : Event → Option (List Text)
  | .raises s => wrapper s
  | .create _ args _ | .showText args _ => some args

def Event.compare : Event → Parsed → Bool
  | .raises _,p => p.invalid
  | .create _ _ expected,p => !p.invalid && expected
  | .showText args answer,p => !p.invalid && Text.equal (spelling args) answer

def accepted (e : Event) :=
  match e.arguments.bind parseArguments with
  | some p => e.compare p
  | none => false

def Conforms (e : Event) :=
  ∃ args p, e.arguments = some args ∧ parseArguments args = some p ∧ e.compare p = true

theorem accepted_iff (e : Event) : accepted e = true ↔ Conforms e := by
  constructor
  · intro ok
    unfold accepted at ok
    cases takeArgs : e.arguments with
    | none => rw [takeArgs] at ok;cases ok
    | some args =>
      rw [takeArgs,Option.bind_some] at ok
      cases parsed : parseArguments args with
      | none => rw [parsed] at ok;cases ok
      | some p =>
        rw [parsed] at ok
        exact ⟨_,_,takeArgs,parsed,ok⟩
  · rintro ⟨_,_,takeArgs,parsed,passed⟩
    rw [accepted,takeArgs,Option.bind_some,parsed]
    exact passed

def h0 := HarnessSelf.initial

inductive Step : Event → TryCatch.World → TryCatch.World → Prop where
  | create (construct : Bool) (ok : Conforms (.create construct args true))
      (read : Reparsed args p) (valid : p.invalid = false)
      (builtin : declared.role 4 = .generatorCtor)
      (target : if construct then (declared.role 4).constructible = true
          else (declared.role 4).callable = true)
      (observable : Created p) : Step (.create construct args true) h h
  | showText (ok : Conforms (.showText args answer)) (read : Reparsed args p)
      (valid : p.invalid = false) (observable : Created p)
      (answerShown : displayed true (spelling args) = some answer) :
      Step (.showText args answer) h h
  | raises (ok : Conforms (.raises s)) (compiled : CompiledWrapper s args)
      (read : Reparsed args p)
      (invalid : p.parameter = .reserved ∨ p.statement = .scoped true)
      (caught : SmCaught.Checked h t) : Step (.raises s) h t

theorem step {e} (ok : accepted e = true) (ready : SmCaught.Ready h) :
    ∃ t, Step e h t ∧ SmCaught.Ready t := by
  have detail := (accepted_iff e).mp ok
  obtain ⟨args,p,input,read,answer⟩ := (accepted_iff e).mp ok
  have checked := separate read
  cases e with
  | create construct a b =>
    cases b with
    | false => exact Bool.false_ne_true (Bool.and_eq_true_iff.mp answer).2 |>.elim
    | true =>
      cases input
      exact ⟨_,.create construct detail checked
        ((Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp answer).1) rfl
        (by cases construct <;> rfl) (created p),ready⟩
  | showText a s =>
    cases input
    exact ⟨_,.showText detail checked ((Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp answer).1)
      (created p) ((exact_display _ _).mpr (Text.equal_iff.mp (Bool.and_eq_true_iff.mp answer).2)),ready⟩
  | raises s =>
    exact ⟨_,.raises detail (wrapped input) checked ((invalid_iff p).mp answer) ready.caught,
      ready.after⟩

inductive Trace : List Event → TryCatch.World → TryCatch.World → Prop where
  | done : Trace [] h h
  | more : Step e h m → Trace es m t → Trace (e::es) h t

def errors : List Event → Nat
  | [] => 0
  | .raises _::es => errors es + 1
  | _::es => errors es

theorem Trace.count (tr : Trace events h t) : SmCaught.Checks (errors events) h t := by
  induction tr with
  | done => exact .zero
  | more first _ rest =>
    cases first with
    | create | showText => exact rest
    | raises _ _ _ _ hit => exact .succ hit rest

theorem Trace.approved (tr : Trace events h t) : events.all accepted = true := by
  induction tr with
  | done => rfl
  | more head _ tail =>
    refine Bool.and_eq_true_iff.mpr ⟨(accepted_iff _).mpr ?_,tail⟩
    cases head <;> assumption

theorem trace_iff (es : List Event) (ready : SmCaught.Ready h) :
    es.all accepted = true ↔ ∃ t, Trace es h t := by
  refine ⟨?_,fun ⟨_,tr⟩ => tr.approved⟩
  induction es generalizing h with
  | nil => exact fun _ => ⟨_,.done⟩
  | cons e es ih =>
    intro ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,checked,after⟩ := step first ready
    obtain ⟨_,later⟩ := ih after rest
    exact ⟨_,.more checked later⟩

end JsProof.Test262.SmGeneratorRuntime
