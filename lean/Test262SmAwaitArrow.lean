import Test262SmAwaitArrowPlan

/-!
The 12 actions per expression have one of two outcomes, all rejecting or only the six asynchronous actions rejecting. Pass includes both caller modes, exact final closure identity and actual legal/illegal totals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAwaitArrow
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open SmAwaitParams (Flavor Goal Code Legal Store)

theorem RunsFrom.atRequest (run : RunsFrom strict xs s t) (hit : x ∈ xs) :
    ∃ i m u, Sequence x false strict order i m ∧ Sequence x true strict order m u := by
  induction run with
  | done => cases hit
  | next step _ ih =>
    cases hit with
    | head => cases step with | run a b => exact ⟨_,_,_,a,b⟩
    | tail _ h => exact ih h

theorem RunsFrom.atSite (run : RunsFrom strict xs s t) (hit : x ∈ xs) (a : Bool)
    (site : j ∈ order) : ∃ h, j.Tried x a strict h := by
  obtain ⟨_,_,_,first,second⟩ := run.atRequest hit
  cases a
  · exact first.each site
  · exact second.each site

inductive Totals : Program → Nat → Nat → Prop where
  | done : Totals [] 0 0
  | forced (both : x.inner.forces = true) (tail : Totals xs n f) :
      Totals (x::xs) n (f+12)
  | inherited (outer : x.inner.forces = false) (tail : Totals xs n f) :
      Totals (x::xs) (n+6) (f+6)

def count : Program → Nat × Nat
  | [] => (0,0)
  | x::xs =>
    let (n,f) := count xs
    if x.both then (n,f+12) else (n+6,f+6)

theorem RunsFrom.counted (run : RunsFrom strict xs s t) (ready : s.Ready) :
    Totals xs (count xs).1 (count xs).2 := by
  induction run with
  | done => exact .done
  | @next x s m xs t step _ ih =>
    have r := ih (step.after ready).1
    cases step with
    | run first _ =>
      rw [count,←first.judged ready]
      cases h : x.inner.forces with
      | true => exact .forced h r
      | false => exact .inherited h r

def approved (p : Program) := !p.isEmpty && p.all Request.matches

def Runs (p : Program) :=
  p.isEmpty = false ∧ ∀ strict, ∃ t, RunsFrom strict p SmAwaitParams.initial t ∧
    t.heap.nodes.length = HarnessSelf.initial.nodes.length+p.length*12 ∧
    t.global = lastFunction p HarnessSelf.initial.nodes.length none ∧
    Totals p (count p).1 (count p).2

theorem approved_iff : approved p = true ↔ Runs p := by
  have ready : SmAwaitParams.initial.Ready := SmCaught.initial
  rw [approved,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨nonempty,tests⟩
    refine ⟨nonempty,fun strict => ?_⟩
    obtain ⟨t,run⟩ := (runs_iff ready strict).mp tests
    exact ⟨t,run,(run.after ready).1,(run.after ready).2,run.counted ready⟩
  · rintro ⟨nonempty,ok⟩
    obtain ⟨t,run,_⟩ := ok true
    exact ⟨nonempty,(runs_iff ready true).mpr ⟨t,run⟩⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {source : String} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmAwaitArrow
