import Test262BinaryRun

/-!
Statement traces for the operator fragment. Parsing, hoisting, and the
final store all refer to the same mode and the same original bytes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)
open ObjectBox (World State)

def run (s : Bool) : Program → World → Option World
  | [],h => some h
  | a::p,h => (advance s h a).bind (run s p)

inductive Runs (s : Bool) : Program → World → World → Prop where
  | done : Runs s [] h h
  | next (step : Passed s h u a) (rest : Runs s p u t) : Runs s (a::p) h t

variable {h t : World} {p : Program} {s : Bool}

theorem Runs.executed (trace : Runs s p h t) : run s p h = some t := by
  induction trace with
  | done => rfl
  | next step _ ih =>
    rw [run,advance_iff.mpr step]
    exact ih

theorem run_iff : run s p h = some t ↔ Runs s p h t := by
  refine ⟨?_,Runs.executed⟩
  induction p generalizing h with
  | nil => intro ok; cases ok; exact .done
  | cons a p ih =>
    rw [run]
    cases step : advance s h a with
    | none => intro ok; cases ok
    | some u => exact fun ok => .next (advance_iff.mp step) (ih ok)

theorem Runs.unique (a : Runs s p h t) (b : Runs s p h u) : t = u :=
  Option.some.inj (a.executed.symm.trans b.executed)

def start (program : Program) : World := declareAll program ObjectBox.initial

def check (strict : Bool) (program : Program) : Bool :=
  program.any Statement.assertion && (run strict program (start program)).isSome

theorem check_iff :
    check s p = true ↔ p.any Statement.assertion = true ∧ ∃ u, Runs s p (start p) u := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨present,ok⟩
    cases h : run s p (start p) with
    | none => rw [h] at ok; cases ok
    | some t => exact ⟨present,t,run_iff.mp h⟩
  · rintro ⟨present,t,trace⟩
    rw [trace.executed]
    exact ⟨present,rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body ts program, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Lex.Scanned false (bytes body) ts ∧
    Parsed strict ts program ∧ program.any Statement.assertion = true ∧
    ∃ u, Runs strict program (start program) u

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse s ts = some p)
    (ok : check s p = true) : Pass s (script s src) :=
  ⟨header,body,ts,p,congrArg (script s) bind,comment,lexed lex,parsed read,check_iff.mp ok⟩

end JsProof.Test262.BinaryScript
