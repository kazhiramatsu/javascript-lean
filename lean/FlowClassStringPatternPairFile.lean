import FlowClassStringPatternPairRun

/-! The observational premise alone cannot establish allocation
    semantics. Incrementing an unrelated counter is undetectable to
    both slot reads, unlike the exact execution of a closed body. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternPair.PairFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringPattern (initial)
open StringPatternValues.ValueFlow (load_iff read_exact lengthCheck length_iff)
open RegExpMatch.AccessFlow (load)
open RegExpArray (Pair guardAt)

def altered (h : World) : World :=
  { (h.allocate closure).2 with extra.issued := h.extra.issued + 1 }

theorem slot_boundary (h : World) :
    Evaluated h .immediate .undef (altered h) ∧
    (∃ site, Flow.Runs machine (argument site .immediate) h .undef (altered h)) ∧
    ¬ Flow.Runs machine (argument .allocate .immediate) h .undef (altered h) := by
  have observed : Evaluated h .immediate .undef (altered h) :=
    .immediate (h.allocate_fresh closure) (h.node_allocate closure) (empty_body _)
  refine ⟨observed,arguments.mpr observed,?_⟩
  intro ran
  have eq : h.extra.issued = h.extra.issued + 1 :=
    congrArg (fun pair : Values.Datum × World => pair.2.extra.issued) (actual.mp ran)
  exact Nat.ne_of_lt (Nat.lt_succ_self _) eq

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringPatternPair.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

def CheckedPass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p t, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Trace p t

theorem checked_iff {strict effective} :
    CheckedPass strict effective ↔
      ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
        parse ts = some p ∧ check p = true := by
  constructor
  · rintro ⟨a,b,ts,p,t,l,r,w⟩
    exact ⟨a,b,ts,p,l,r,check_iff.mp ⟨t,w⟩⟩
  rintro ⟨a,b,ts,p,l,r,w⟩
  obtain ⟨t,trace⟩ := check_iff.mpr w
  exact ⟨a,b,ts,p,t,l,r,trace⟩

theorem CheckedPass.pass {strict effective}
    (ok : CheckedPass strict effective) : Pass strict effective := by
  obtain ⟨a,b,ts,p,l,r,w⟩ := checked_iff.mp ok
  exact pass_iff.mpr ⟨a,b,ts,p,l,r,verified w⟩

theorem checked_pass {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : RegExpScan.lexCut a b body = .ok ts) (read : parse ts = some program)
    (ok : check program = true) : CheckedPass strict (script strict src) :=
  checked_iff.mpr ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,read,ok⟩

end JsProof.Test262.StringPatternPair.PairFlow
