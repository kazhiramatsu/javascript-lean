import Test262SmClassEnvironmentsStatic

/-!
Six fresh exceptions in order and seven independent success observations, including the method executed after changing the outer class binding. Both eval contexts are proved for each admitted Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassEnvironments
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

def Alias.ok (a : Alias) :=
  decide (a.className ≠ a.saved) && decide (replacement a.updated = replacement a.expected)

def Final (a : Alias) := replacement a.updated = replacement a.expected ∧ Rebound a

theorem final_iff {a} : Alias.ok a = true ↔ Final a := by
  rw [Alias.ok,Bool.and_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff]
  exact ⟨fun ok => ⟨ok.2,rebound ok.1 ok.2⟩,fun ok => ⟨ok.2.2.1,ok.1⟩⟩

def comparisons (ps : Nested × Nested) :=
  decide (comparison ps.1 = some ps.1.expected) && decide (comparison ps.2 = some ps.2.expected)

theorem comparisons_iff {ps} : comparisons ps = true ↔ Compared ps.1 ∧ Compared ps.2 := by
  rw [comparisons,Bool.and_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff,compared_iff,compared_iff]

def answers (ps : Parameter × Parameter) :=
  decide (Defaults.lookup ps.1.body (parameterScope ps.1) = some (num ps.1.expected)) &&
  decide (Defaults.lookup ps.2.body (parameterScope ps.2) = some (num ps.2.expected))

theorem answers_iff {ps} : answers ps = true ↔ Argument ps.1 ∧ Argument ps.2 := by
  rw [answers,Bool.and_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff,argument_iff,argument_iff]

def approved (p : Program) :=
  ((p.first.ok && p.second.ok) &&
    ((decode false p.declaration).isSome && (decode true p.expression).isSome)) &&
  ((comparisons p.distinct && answers p.parameters) && (p.shadow.ok && p.saved.ok))

abbrev h0 := HarnessSelf.initial
abbrev h1 := errors h0
abbrev h2 := errors h1
abbrev h3 := next .reference h2

def Runs (p : Program) :=
  ((Throws p.first h0 ∧ Throws p.second h1) ∧
    (Early false p.declaration h2 ∧ Early true p.expression h3)) ∧
  (((Compared p.distinct.1 ∧ Compared p.distinct.2) ∧
    (Argument p.parameters.1 ∧ Argument p.parameters.2)) ∧ (Shadowed p.shadow ∧ Final p.saved))

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  have s := SmIntrinsicError.initial
  have t := advanced s
  have u := advanced t
  rw [approved,Bool.and_eq_true_iff,Bool.and_eq_true_iff,Bool.and_eq_true_iff,throws_iff s,
    throws_iff t,Bool.and_eq_true_iff,early_iff u,early_iff (u.after .reference),
    Bool.and_eq_true_iff,Bool.and_eq_true_iff,comparisons_iff,answers_iff,Bool.and_eq_true_iff,
    shadow_iff,final_iff]
  exact Iff.rfl

theorem Runs.exceptions {p} (ok : Runs p) :
    Checked .typeError h0 (next .typeError h0) ∧ Checked .typeError (next .typeError h0) h1 ∧
    Checked .typeError h1 (next .typeError h1) ∧ Checked .typeError (next .typeError h1) h2 ∧
    Checked .reference h2 h3 ∧ Checked .reference h3 (next .reference h3) :=
  ⟨ok.1.1.1.caught,ok.1.1.1.repeated,ok.1.1.2.caught,ok.1.1.2.repeated,
    ok.1.2.1.caught,ok.1.2.2.caught⟩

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

end JsProof.Test262.SmClassEnvironments
