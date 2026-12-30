import Test262SmStrictPrologueRead

/-!
An ordinary direct eval observes its caller mode. Function gets an independent body with LF fences. A failed recognition gives no error witness. Each expected early error enters its own operation, allocates a fresh SyntaxError and checks the inherited constructor through the harness handler. Message arguments cannot determine this check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictPrologue
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open SmStrictLegacy (Sequence Atom Admissible Decoded decoded_iff)

open SmStrictSyntax (identity block prepared)
open GeneratorMeta (repack)
open TryCatch (World)

def parent (caller : Bool) : Route → Bool
  | .direct => caller
  | .construct => false

def input (q : Probe) :=
  match q.route with
  | .direct => q.code
  | .construct => block q.code

def rejects (caller : Bool) (q : Probe) : Bool :=
  match SmStrictLegacy.inner (input q) with
  | none => false
  | some s => s.invalid (parent caller q.route)

def early (caller : Bool) (code : Text) :=
  match SmStrictLegacy.inner code with
  | none => false
  | some s => s.invalid caller

def Entered (caller : Bool) (q : Probe) (h : World) :=
  match q.route with
  | .direct => EvalResult.Performs (SmCaught.engine (early caller)) true
      ⟨caller,true⟩ (.primitive (.text q.code)) h .syntaxError h
  | .construct => DynamicFunction.Prepared identity identity () [q.code] (.ok ⟨[],q.code⟩,())

def Error (caller : Bool) (q : Probe) :=
  ∃ s, Decoded (input q) s ∧ ¬ Admissible (s.mode (parent caller q.route)) s

theorem rejected {caller q} : rejects caller q = true ↔ Error caller q := by
  constructor
  · intro h
    unfold rejects at h
    cases e : SmStrictLegacy.inner (input q) with
    | none => rw [e] at h; cases h
    | some s =>
      rw [e] at h
      exact ⟨s,decoded_iff.mp e,SmStrictLegacy.wrong_iff.mp h⟩
  · rintro ⟨s,ok,bad⟩
    unfold rejects
    rw [decoded_iff.mpr ok]
    exact SmStrictLegacy.wrong_iff.mpr bad

theorem Error.entered {caller q} (ok : Error caller q) (h : World) : Entered caller q h := by
  cases q with
  | mk r code msg =>
    cases r with
    | direct => exact SmCaught.rejected_iff.mp (rejected.mpr ok) caller true h
    | construct => exact prepared _

theorem independent (caller : Bool) (r : Route) (src a b : Text) :
    rejects caller ⟨r,src,a⟩ = rejects caller ⟨r,src,b⟩ := rfl

inductive Series (caller : Bool) : List Probe → World → World → Prop where
  | nil : Series caller [] h h
  | cons (bad : Error caller q) (step : Entered caller q h) (caught : SmCaught.Checked h t)
      (more : Series caller qs t u) : Series caller (q::qs) h u

theorem Series.state (ok : Series caller qs h t) : SmCaught.Checks qs.length h t := by
  induction ok with
  | nil => exact .zero
  | cons _ _ hit _ ih => exact .succ hit ih

theorem Series.lookup (ok : Series caller qs h t) {q} (mem : q ∈ qs) :
    Error caller q ∧ ∃ s u, Entered caller q s ∧ SmCaught.Checked s u := by
  induction ok with
  | nil => cases mem
  | cons bad step caught more ih =>
    cases mem with
    | head => exact ⟨bad,_,_,step,caught⟩
    | tail _ tail => exact ih tail

theorem series_iff {caller qs} (ok : SmCaught.Ready h) :
    qs.all (rejects caller) = true ↔ ∃ t, Series caller qs h t := by
  induction qs generalizing h with
  | nil =>
    exact ⟨fun _ => ⟨h,.nil⟩,fun _ => rfl⟩
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true,rejected,ih ok.after]
    constructor
    · rintro ⟨bad,t,tail⟩
      exact ⟨t,.cons bad (bad.entered h) ok.caught tail⟩
    · rintro ⟨t,run⟩
      cases run with
      | cons bad _ caught tail =>
        obtain ⟨_,_,_,_,rfl⟩ := caught
        exact ⟨bad,t,tail⟩

end JsProof.Test262.SmStrictPrologue
