import Test262SmEvalSyntaxRead

/-!
Three SpiderMonkey staging families with repeated direct eval. Syntax checking is independent of Script strictness on this restricted input. Each accepted assert.throws catches the real constructor and preserves the caller globals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmEvalSyntax
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def globals (p : Program) : Object :=
  let g := (HarnessSelf.initial.node 1).getD {}
  let names := (key "eval",Descriptor.data (.object 35) true false true)::g.properties
  match p.summary with
  | none => {g with properties := names}
  | some (n,msg) =>
    {g with properties := TryCatch.global "BUGNUMBER" (num n)::
      TryCatch.global "summary" (.primitive (.text msg))::names}

def start (p : Program) : World :=
  let h := HarnessSelf.initial.setNode 1 (globals p)
  (h.allocate {prototype := some 27}).2

theorem present (p : Program) : SmCaught.Ready (start p) ∧
    (start p).node 1 = some (globals p) ∧
    fetch true "eval" (start p) = some (.object 35) ∧
    fetch false "eval" (start p) = some (.object 35) := by
  obtain ⟨o,xs⟩ := p
  cases o <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem summary (xs n msg) (strict : Bool) :
    let h := start ⟨some (n,msg),xs⟩
    fetch strict "BUGNUMBER" h = some (num n) ∧
    fetch strict "summary" h = some (.primitive (.text msg)) := by
  cases strict <;> exact ⟨rfl,rfl⟩

inductive Attempts : List Test → World → World → Prop where
  | done : Attempts [] h h
  | raised (read : Recovered x.code) (call : SmCaught.Rejected invalid x.code)
      (asserted : SmCaught.Checked h m) (next : Attempts xs m t) : Attempts (x::xs) h t

theorem Attempts.steps (ok : Attempts xs h t) : SmCaught.Checks xs.length h t := by
  induction ok with
  | done => exact .zero
  | raised _ _ asserted _ rest => exact .succ asserted rest

def allBad (xs : List Test) := xs.all fun x => invalid x.code

theorem allBad_iff (ready : SmCaught.Ready h) :
    allBad xs = true ↔ ∃ t, Attempts xs h t := by
  constructor
  · induction xs generalizing h with
    | nil => exact fun _ => ⟨h,.done⟩
    | cons x xs ih =>
      rw [allBad,List.all_cons,Bool.and_eq_true]
      rintro ⟨bad,others⟩
      obtain ⟨t,tail⟩ := ih ready.after others
      exact ⟨t,.raised (recovered_iff.mp bad) (SmCaught.rejected_iff.mp bad) ready.caught tail⟩
  · rintro ⟨t,ok⟩
    clear ready
    induction ok with
    | done => rfl
    | raised read _ _ _ ih =>
      rw [allBad,List.all_cons,Bool.and_eq_true]
      exact ⟨recovered_iff.mpr read,ih⟩

def approved (p : Program) := !p.assertions.isEmpty && allBad p.assertions

def Runs (p : Program) :=
  p.assertions.isEmpty = false ∧
  ∃ t, Attempts p.assertions (start p) t ∧
    t.nodes.length = (start p).nodes.length + p.assertions.length ∧
    t.extra = (start p).extra ∧ t.node 1 = some (globals p)

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,Bool.not_eq_true',allBad_iff (present p).1]
  constructor
  · rintro ⟨someTests,t,trace⟩
    obtain ⟨size,locals,preserved⟩ := trace.steps.state
    exact ⟨someTests,t,trace,size,locals,preserved _ _ (present p).2.1⟩
  · rintro ⟨someTests,t,trace,_⟩
    exact ⟨someTests,t,trace⟩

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

end JsProof.Test262.SmEvalSyntax
