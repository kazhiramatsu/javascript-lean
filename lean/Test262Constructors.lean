import Test262ConstructorCalls

/-! A closed positive Script first probes a built-in method with
isConstructor.js and then checks one or more TypeErrors. Only the first
syntactic global selects the method family. Every new expression is
resolved independently against that same table. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Constructors
open Properties Values

abbrev Library := String → Table

inductive Attempts (table : Table) (now : Number) : List Statement → Nat → Nat → Prop where
  | done : Attempts table now [] n n
  | next : EvaluateNew table now a start .typeError mid →
      Attempts table now rest mid stop →
      Attempts table now (.attempt a :: rest) start stop

def checkedAttempt (table : Table) : Statement → Bool
  | .attempt a => a.check table
  | _ => false

theorem attempts_run {table : Table} {ss : List Statement}
    (ok : ss.all (checkedAttempt table) = true) (now : Number) (start : Nat) :
    ∃ stop, Attempts table now ss start stop := by
  induction ss generalizing start with
  | nil => exact ⟨_,.done⟩
  | cons s rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases s with
    | probe => cases ok.1
    | attempt a =>
      have ev := Attempt.run (a := a) (table := table) ok.1 now start
      obtain ⟨last,more⟩ := ih ok.2 (evaluate start a.arguments).2
      exact ⟨last,.next ev more⟩

theorem Attempts.checked {table : Table} {now : Number} {ss : List Statement}
    {start stop : Nat} (ev : Attempts table now ss start stop) :
    ss.all (checkedAttempt table) = true := by
  induction ev with
  | done => rfl
  | next first _ ih =>
    rw [List.all_cons,Bool.and_eq_true]
    exact ⟨first.checked,ih⟩

theorem Attempts.deterministic {table : Table} {now later : Number}
    {ss : List Statement} {start stop finish : Nat}
    (a : Attempts table now ss start stop) (b : Attempts table later ss start finish) :
    stop = finish := by
  induction a generalizing finish with
  | done => cases b; rfl
  | next first _ ih =>
    cases b with
    | next second rest =>
      have mid := first.result.2.trans second.result.2.symm
      cases mid
      exact ih rest

def check (library : Library) : List Statement → Bool
  | .probe _ p _ :: rest =>
    let table := library p.root
    (lookup table p.names).isSome && !rest.isEmpty && rest.all (checkedAttempt table)
  | _ => false

inductive Completes (library : Library) : List Statement → Prop where
  | script {form : Probe} {p : Path} {msg : Option Text} {rest : List Statement} :
    PassedProbe (library p.root) form p → rest ≠ [] →
    (∀ now start, ∃ stop, Attempts (library p.root) now rest start stop) →
    Completes library (.probe form p msg :: rest)

theorem completes_iff (library : Library) (ss : List Statement) :
    check library ss = true ↔ Completes library ss := by
  constructor
  · intro ok
    cases ss with
    | nil => cases ok
    | cons s rest =>
      cases s with
      | attempt => cases ok
      | probe form p msg =>
        simp only [check,Bool.and_eq_true] at ok
        refine .script ((probe_iff _ _ _).mp ok.1.1) ?_ (attempts_run ok.2)
        intro empty
        subst rest
        cases ok.1.2
  · intro done
    cases done with
    | script probe nonempty attempts =>
      obtain ⟨_,executed⟩ := attempts Number.posZero 0
      simp only [check,Bool.and_eq_true]
      refine ⟨⟨(probe_iff _ _ _).mpr probe,?_⟩,executed.checked⟩
      rw [Bool.not_eq_true']
      exact List.isEmpty_eq_false_iff.mpr nonempty

def Pass (library : Library) (strict : Bool) (effective : String) : Prop :=
  ∃ ts ss, Arrow.Lexed strict effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧
    Completes library ss

theorem pass (library : Library) {src header body : String} {ts : Tokens}
    {ss : List Statement}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Arrow.lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check library ss = true) (strict : Bool) :
    Pass library strict (script strict src) :=
  ⟨ts,ss,Arrow.lexed bind comment tokens strict,parsed,nonempty,(completes_iff library ss).mp ok⟩

theorem Pass.probe {library : Library} {strict : Bool} {effective : String}
    (proved : Pass library strict effective) :
    ∃ ts form target msg rest entry,
      Arrow.Lexed strict effective ts ∧ parse ts = some (.probe form target msg :: rest) ∧
      entry ∈ library target.root ∧ entry.owner ++ [entry.key] = target.names ∧
      ¬ Constructible (.method entry) ∧ HelperReturns (.method entry) false ∧
      rest ≠ [] ∧ ∀ now start, ∃ stop, Attempts (library target.root) now rest start stop := by
  obtain ⟨ts,_,lexed,parsed,_,done⟩ := proved
  cases done with
  | script probe nonempty attempts =>
    obtain ⟨entry,_,bound,_,_⟩ := probe
    obtain ⟨mem,_,_,names⟩ := bound.member
    exact ⟨ts,_,_,_,_,entry,lexed,parsed,mem,names,method_not_constructor _,
      helper_false _,nonempty,attempts⟩

end JsProof.Test262.Constructors
