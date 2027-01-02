import FlowForOfArrayInstall

/-!
A successful regular script computes the entire comparison log before
checking its length. The error script records a thrown value and the
resulting getter log. Neither program consumes a proposed observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfArrayComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ForOf.Sparse (Slots Atom Method Store Compared Inspected realm calls receiver number Log Walk)
open Objects.Assign (indexKey lengthKey)
open AnnexIteration (pull pull_iff)
variable {xs : Slots} {o : Objects.Object} {m : Method} {i n : Nat} {r : ForOf.Sparse.Result}
  {lines : Log} {line : List Compared} {s t : Store}
open ForOf.Sparse (Literal width callsIn failure access)

open ForOf.Sparse (Proven read check)
abbrev Program := ForOf.Sparse.Program
variable {p : Program} {strict : Bool} {source : String}

def Observed : Program → Prop
  | .iterate xs m n => ∃ o log, Trace (create xs) () o () ∧
      Trace (walk m o 0 xs.length) (realm o) log (realm o) ∧ log.length = n
  | .throwing n => (∃ o, Failed o) ∧ n = 0

theorem recovered (got : Trace (create xs) () o ())
    (ran : Trace (walk m o 0 xs.length) (realm o) lines (realm o)) :
    lines = ForOf.Sparse.trace xs m 0 xs.length ∧ lines.length = xs.length ∧
    callsIn lines = xs.length * width m ∧
    ∀ row ∈ lines, ∀ observation ∈ row, observation.left = observation.right := by
  have lit := create_iff.mp got
  have fits := size got
  obtain ⟨rfl,_⟩ := unique (canonical lit fits (Nat.zero_add _) m) ran
  exact ⟨rfl,ForOf.Sparse.trace_length,ForOf.Sparse.trace_count ..,
    (ForOf.Sparse.literal_walk lit fits m (Nat.zero_add _)).final.2.2⟩

theorem observed_iff : Observed p ↔ Proven p := by
  constructor
  · intro obs
    cases p with
    | throwing n =>
      obtain ⟨⟨_,abrupt⟩,rfl⟩ := obs
      exact .caught (failed_iff.mp abrupt)
    | iterate xs m n =>
      obtain ⟨o,log,got,ran,count⟩ := obs
      obtain ⟨same,len,calls,_⟩ := recovered got ran
      have eq := count.symm.trans len
      rw [eq]
      rw [same] at ran calls
      exact .all (size got) (create_iff.mp got)
        ((walk_iff (create_iff.mp got) (size got) (Nat.zero_add _)).mp ran).1 calls
  · intro h
    cases h with
    | caught aborted => exact ⟨⟨_,failed_iff.mpr aborted⟩,rfl⟩
    | all small lit walk count =>
      exact ⟨_,_,create_iff.mpr lit,canonical lit small (Nat.zero_add _) _,ForOf.Sparse.trace_length⟩

theorem check_iff : check p = true ↔ Observed p :=
  ForOf.Sparse.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith ForOf.lexAll strict source ts ∧ read ts = some p ∧ Observed p

theorem pass_iff : Pass strict source ↔ ForOf.Sparse.Pass strict source :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff)

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : ForOf.lexAll body = .ok ts) (parsed : read ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith ForOf.lexAll bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay (ok : Pass strict source) :
    ∃ ts p, LexedWith ForOf.lexAll strict source ts ∧ read ts = some p ∧ check p = true :=
  ForOf.Sparse.replay (pass_iff.mp ok)

end JsProof.Test262.ForOfArrayComposition
