import Test262SmMethodLiteralRead

/-!
One normal Script checks both sets of malformed Function inputs, all ordinary-object slices, the two generated loops by induction, and the separately caught TypeError and ReferenceError. Earlier errors remain allocated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodLiteral
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)
open SmMethodGrammar (Errors)
open TryCatch (World)

def GeneratedCheck.good (g : GeneratedCheck) :=
  decide (0 < g.size ∧ g.size ≤ Arrays.maxLength ∧
    g.expected = ascii "ok" ∧ g.finalExpected = ascii "all ok")

structure Reads (g : GeneratedCheck) : Prop where
  allowed : 0 < g.size ∧ g.size ≤ Arrays.maxLength
  loopValue : g.expected = ascii "ok"
  endValue : g.finalExpected = ascii "all ok"
  run : Generated.Executed g.size
  calls : ∀ i, i < g.size → Generated.Called g.size i (Generated.name i) (Generated.label i)
    (.primitive (.text g.expected))
  last : Generated.Called g.size g.size Generated.finalName (ascii "bar")
    (.primitive (.text g.finalExpected))

theorem reads_iff {g : GeneratedCheck} : g.good = true ↔ Reads g := by
  constructor
  · intro ok
    obtain ⟨pos,limit,a,b⟩ := of_decide_eq_true ok
    refine ⟨⟨pos,limit⟩,a,b,Generated.executed limit,?_,?_⟩
    · rw [a]
      exact fun _ => Generated.member limit
    · rw [b]
      exact Generated.closing _
  · intro ok
    exact decide_eq_true ⟨ok.allowed.1,ok.allowed.2,ok.loopValue,ok.endValue⟩

def approved (p : Program) :=
  p.before.all SmMethodGrammar.rejected && checkAll p.rows &&
  p.afterArgs.all SmMethodGrammar.rejected && checkAll p.keys &&
  p.generated.good && checkAll p.calls && checkFault p.duplicate wrong &&
  checkAll p.strictCalls && checkFault p.reference missing

structure Runs (p : Program) : Prop where
  history : ∃ a b c d, Errors p.before HarnessSelf.initial a ∧ Ready a ∧
    All p.rows ∧ Errors p.afterArgs a b ∧ Ready b ∧
    All p.keys ∧ Reads p.generated ∧ All p.calls ∧
    (∃ s, Steps start p.duplicate s ∧ Wrong s) ∧ Checked .typeError b c ∧
    All p.strictCalls ∧ (∃ t, Steps start p.reference t ∧ Missing t) ∧
    ∀ strict, Absent strict c d
  computed : Increment 0 "foo1" ∧ Increment 1 "foo2" ∧ Increment 2 "foo3"
  symbols : uniqueKey ≠ registeredKey

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  unfold approved
  simp only [Bool.and_eq_true_iff,all_iff,reads_iff,fault_iff wrong_iff,fault_iff missing_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨firstErrors,args⟩,nextErrors⟩,keys⟩,loop⟩,calls⟩,duplicate⟩,strictCalls⟩,ref⟩
    obtain ⟨a,ea,ready⟩ := (SmMethodGrammar.errors_iff SmIntrinsicError.initial).mp firstErrors
    obtain ⟨b,eb,after⟩ := (SmMethodGrammar.errors_iff ready).mp nextErrors
    refine ⟨⟨a,b,_,_,ea,ready,args,eb,after,keys,loop,calls,duplicate,
      after.checked .typeError,strictCalls,ref,fun strict => absent strict (after.after _)⟩,
      ⟨first,second,third⟩,?_⟩
    exact fun same => (distinctSymbols _ _).1 (Key.symbol.inj same)
  · rintro ⟨⟨a,b,_,_,ea,ready,args,eb,after,keys,loop,calls,duplicate,_,strictCalls,ref,_⟩,_⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨(SmMethodGrammar.errors_iff SmIntrinsicError.initial).mpr ⟨a,ea,ready⟩,
      args⟩,(SmMethodGrammar.errors_iff ready).mpr ⟨b,eb,after⟩⟩,keys⟩,loop⟩,calls⟩,duplicate⟩,
      strictCalls⟩,ref⟩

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


theorem Pass.observed (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
      (∀ x ∈ p.before, SmMethodGrammar.Fault x) ∧
      (∀ y ∈ p.afterArgs, SmMethodGrammar.Fault y) ∧ Reads p.generated ∧
      (∃ s, Steps start p.duplicate s ∧ Wrong s) ∧
      (∃ t, Steps start p.reference t ∧ Missing t) ∧
      ∃ c d, Absent strict c d := by
  obtain ⟨ts,p,spelled,parsed,ran⟩ := ok
  obtain ⟨_,_,_,_,a,_,_,b,_,_,loop,_,wrong,_,_,missing,ending⟩ := ran.history
  exact ⟨ts,p,spelled,parsed,a.effects.2.2.2,b.effects.2.2.2,loop,wrong,missing,_,_,ending strict⟩

end JsProof.Test262.SmMethodLiteral
