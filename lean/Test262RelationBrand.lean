import Test262RelationBrandParse
import Test262RelationBrandObserve

/-!
The two-mode and yield-as-a-variable readers remain separate at the certificate boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationBrand
def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩



def PassSloppy (src : String) :=
  ∃ ts p, LexedWith lex false src ts ∧ parseSloppy ts = some p ∧ Effects p

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parseSloppy ts = some p)
    (ok : check p = true) : PassSloppy (script false raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens false,parsed,(check_iff p).mp ok⟩

theorem replay_sloppy {src} (ok : PassSloppy src) :
    ∃ ts p, LexedWith lex false src ts ∧ parseSloppy ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩

theorem reached {p} (ok : Effects p) {source answer}
    (test : Probe.answer source answer ∈ p.probes) :
    ∃ gate h w t, setup p.form = some (gate,h) ∧ Answer p.form gate w source answer t := by
  obtain ⟨gate,h,last,prepared,steps,_⟩ := ok
  obtain ⟨w,t,run⟩ := steps.each test
  exact ⟨gate,h,w,t,prepared,run⟩

theorem zero {form gate w ps t} (steps : ComputedAccess.Steps (Executed form gate) w ps t)
    {c n} (probe : Probe.counter c n ∈ ps) : n = w.counts.read c := by
  induction steps with
  | done => cases probe
  | next run _ ih =>
    cases probe with
    | head => exact run.1.symm
    | tail _ item => rw [ih item,run.counters]

end JsProof.Test262.RelationBrand
