import FlowIntrinsicTypeBinding
import Test262IntrinsicTypeWitness

/-!
The source grammar has one type or length probe, optionally followed
by the NaN comparison. The resolver, callable table and initialized global
are shared throughout. No invoke or construct operation substitutes for
the typeof observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicTypeComposition
open Objects IntrinsicType IntrinsicPlans
open IntrinsicOwn (HasSlot Reads)
open GeneratorMeta (V key)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {h t u : Heap S} {gl i j : ObjectId}
  {path : IntrinsicType.Path} {claim : IntrinsicType.Claim} {calls : Callability}
  {v x : V} {p : IntrinsicType.Program} {probe : Probe} {shape : IntrinsicType.Shape}

def program (gl : ObjectId) (calls : Callability) (p : IntrinsicType.Program) : Code S Unit :=
  (firstRead gl p.claim).bind fun value =>
    seq (compare calls value p.claim.probe p.claim.expected)
      (extra gl p.claim value p.notNaN)

def At (h t : Heap S) (gl : ObjectId) (calls : Callability) (v : V)
    (p : IntrinsicType.Program) : Prop :=
  Initialized h t gl p.claim v ∧ Operand t gl p.claim v ∧
    Observed t calls p.claim.probe v p.claim.expected ∧
    (p.notNaN = true → Operand t gl p.claim v ∧ v ≠ .primitive (.number .nan))

theorem program_iff (vars : Declared h gl p.claim) (path : Resolves h gl p.claim.source v) :
    Trace (program gl calls p) h () t ↔ At h t gl calls v p := by
  rw [trace_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,tail⟩
    obtain ⟨init,seen,rfl⟩ := (first_iff vars path).mp first
    obtain ⟨_,cmp,last⟩ := seq_iff.mp tail
    obtain ⟨observed,rfl⟩ := compare_iff.mp cmp
    obtain ⟨done,rfl⟩ := extra_iff.mp last
    exact ⟨init,seen,observed,done⟩
  · rintro ⟨init,seen,observed,done⟩
    exact ⟨v,t,(first_iff vars path).mpr ⟨init,seen,rfl⟩,
      seq_iff.mpr ⟨_,compare_iff.mpr ⟨observed,rfl⟩,extra_iff.mpr ⟨done,rfl⟩⟩⟩

theorem ran_iff (vars : Declared h gl p.claim) (path : Resolves h gl p.claim.source v) :
    (∃ t, Trace (program gl calls p) h () t) ↔ Ran h gl calls v p :=
  exists_congr fun _ => program_iff vars path

theorem after (vars : Declared h gl p.claim) (path : Resolves h gl p.claim.source v)
    (live : Live h gl calls shape v) (run : Trace (program gl calls p) h () t) :
    Live t gl calls shape v ∧ t.extra = h.extra ∧ (p.claim.alias = none → t = h) := by
  have init := ((program_iff vars path).mp run).1
  unfold Initialized at init
  cases tag : p.claim.alias with
  | none =>
    rw [tag] at init
    change t = h at init
    cases init
    exact ⟨live,rfl,fun _ => rfl⟩
  | some name =>
    rw [tag] at init
    change IntrinsicOwn.Published h t gl (key name) v at init
    exact ⟨live.after init,init.extra,fun bad => by cases bad⟩

def Executes (p : IntrinsicType.Program) (shape : IntrinsicType.Shape) : Prop :=
  ∀ (S : Type) (h : Heap S) (gl : ObjectId) (calls : Callability) (v : V),
    Resolves h gl p.claim.source v → Live h gl calls shape v → Declared h gl p.claim →
      ∃ t, Trace (program gl calls p) h () t

theorem executes_iff : Executes p shape ↔ p.Executes shape := by
  constructor
  · exact fun run _ _ _ _ _ path live vars =>
      (ran_iff vars path).mp (run _ _ _ _ _ path live vars)
  · exact fun run _ _ _ _ _ path live vars =>
      (ran_iff vars path).mpr (run _ _ _ _ _ path live vars)

def File (p : IntrinsicType.Program) := ∃ s, Approved p s ∧ Executes p s

theorem file_iff : File p ↔ p.Success :=
  exists_congr fun _ => and_congr_right fun _ => executes_iff

theorem realized (ok : File p) :
    ∃ s t, Approved p s ∧ Trace (program 0 s.callable p) (exampleHeap p.claim s) () t := by
  obtain ⟨s,approve,run⟩ := ok
  obtain ⟨_,trace⟩ := run _ _ _ _ _ (example_path p.claim s)
    (example_live p.claim s) (example_vars approve.separate)
  exact ⟨_,_,approve,trace⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ IntrinsicType.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : IntrinsicType.Tokens} {p : IntrinsicType.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  pass_iff.mpr (IntrinsicType.pass bind comment lex read checked strict)

end JsProof.Test262.IntrinsicTypeComposition
