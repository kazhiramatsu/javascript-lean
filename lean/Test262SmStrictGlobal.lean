import Test262SmStrictGlobalOrder
import Test262SmStrictGlobalErrors

/-!
The containing Script's mode does not override the helper functions' code. A direct eval inside their catch boundary is strict exactly when the source itself requests it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictGlobal
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open Objects.Compound.Env (Context Record Resolves resolve_iff)
open SmStrictSyntax (analyze Shape Decoded decoded_iff directive)


def check (p : Program) : Option Bool := do
  let n ← both .missing p.missing
  let _ ← both .declared p.declared
  let _ ← both .compiled p.compiled
  pure (!p.attempts.isEmpty && p.attempts.all (succeeded (num n) p))

def approved (p : Program) :=
  match check p with
  | some true => true
  | _ => false

structure Trace (p : Program) (n j k : Nat) (t : SmStrictSyntax.Store) : Prop where
  recovered : Retry p.missing n
  privateFrame : Scoped (num n) p.declared true j
  callerFrame : Scoped (num n) p.declared false j
  strictBody : OnlyParse (num n) p.compiled true k
  looseBody : OnlyParse (num n) p.compiled false k
  nonempty : p.attempts.isEmpty = false
  errors : Steps (num n) p p.attempts SmStrictSyntax.initial t

def Runs (p : Program) := ∃ n j k t, Trace p n j k t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  have success : approved p = true ↔ check p = some true := by
    unfold approved
    cases check p with
    | none => decide
    | some b => cases b <;> decide
  rw [success]
  constructor
  · intro hit
    obtain ⟨n,first,h1⟩ := unpack hit
    obtain ⟨j,second,h2⟩ := unpack h1
    obtain ⟨k,third,h3⟩ := unpack h2
    have ⟨nz,seen⟩ := Bool.and_eq_true_iff.mp (Option.some.inj h3)
    obtain ⟨t,steps⟩ := (all_iff _ _ SmStrictSyntax.ready _).mp seen
    have b := pair_iff.mp second
    have c := pair_iff.mp third
    exact ⟨n,j,k,t,retry (pair_iff.mp first),scoped_var _ b.1,scoped_var _ b.2,
      untouched _ c.1,untouched _ c.2,(Bool.not_eq_true' _).mp nz,steps⟩
  · rintro ⟨n,j,k,t,r⟩
    have b : ReadBoth .declared p.declared j := ⟨r.privateFrame.parsed,r.callerFrame.parsed⟩
    have c : ReadBoth .compiled p.compiled k := ⟨r.strictBody.parsed,r.looseBody.parsed⟩
    refine repack (pair_iff.mpr r.recovered.parsed)
      (repack (pair_iff.mpr b) (repack (pair_iff.mpr c) (congrArg some ?_)))
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.not_eq_true' _).mpr r.nonempty,
      (all_iff _ _ SmStrictSyntax.ready _).mpr ⟨t,r.errors⟩⟩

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

end JsProof.Test262.SmStrictGlobal
