import Test262SmAwaitParamsRun

/-!
The test function is hoisted before its bare call. Both helpers discard the expression result. A direct eval of a declaration has no persistent global f, including on successful sloppy calls inside a helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAwaitParams
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def validInput (x : Input) :=
  decide (decode x.source = some x.code) && decide (x.code.valid = x.normal)

inductive Executes (strict : Bool) : Program → Store → Store → Prop
  | done : Executes strict [] s s
  | more {x : Input} (read : decode x.source = some x.code)
      (checked : Checked decode x ⟨strict,true⟩ s)
      (rest : Executes strict xs (s.advance ⟨strict,true⟩ x.code) t) :
      Executes strict (x::xs) s t

theorem executes_iff {s : Store} {p : Program} (ready : s.Ready) (strict) :
    p.all validInput = true ↔ ∃ t, Executes strict p s t := by
  induction p generalizing s with
  | nil =>
    exact ⟨fun _ => ⟨s,.done⟩,fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,validInput,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq,ih (ready.after ⟨strict,true⟩ x.code)]
    constructor
    · rintro ⟨⟨parsed,valid⟩,t,done⟩
      exact ⟨t,.more parsed ((checked_iff ready parsed _).mpr valid) done⟩
    · rintro ⟨t,run⟩
      cases run with
      | more read checked rest => exact ⟨⟨read,(checked_iff ready read _).mp checked⟩,t,rest⟩

theorem Executes.after (steps : Executes strict xs s t) :
    t.global = s.global ∧ t.heap.nodes.length = s.heap.nodes.length+xs.length ∧
    ∀ i o, s.heap.node i = some o → t.heap.node i = some o := by
  induction steps with
  | done => exact ⟨rfl,rfl,fun _ _ old => old⟩
  | more _ _ _ ih =>
    exact ⟨ih.1.trans (Store.direct _ _ _),by
      rw [ih.2.1,Store.size,List.length_cons,Nat.add_assoc,Nat.add_comm 1],
      fun i o old => ih.2.2 i o (Store.retains _ _ _ old)⟩

theorem Executes.reached (steps : Executes strict xs s t) (hit : x ∈ xs) :
    (∃ ts, AnnexConflict.Recovered x.source ts ∧ classify ts = some x.code) ∧
    ∃ h, Checked decode x ⟨strict,true⟩ h := by
  induction steps with
  | done => cases hit
  | more read checked _ ih =>
    cases List.mem_cons.mp hit with
    | inl same => cases same;exact ⟨decoded read,_,checked⟩
    | inr more => exact ih more

def approved (p : Program) := !p.isEmpty && p.all validInput

def Runs (p : Program) :=
  p.isEmpty = false ∧ ∀ strict, ∃ t, Executes strict p initial t ∧
    t.global = none ∧ t.heap.nodes.length = HarnessSelf.initial.nodes.length + p.length

theorem approved_iff : approved p = true ↔ Runs p := by
  have ready : initial.Ready := SmCaught.initial
  rw [approved,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨nonempty,eligible⟩
    refine ⟨nonempty,fun strict => ?_⟩
    obtain ⟨t,ok⟩ := (executes_iff ready strict).mp eligible
    exact ⟨t,ok,ok.after.1,ok.after.2.1⟩
  · rintro ⟨nonempty,ok⟩
    obtain ⟨t,steps,_⟩ := ok true
    exact ⟨nonempty,(executes_iff ready true).mpr ⟨t,steps⟩⟩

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

end JsProof.Test262.SmAwaitParams
