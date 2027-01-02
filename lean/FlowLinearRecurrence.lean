import FlowLinearPort

/-!
A loop with an arbitrary instruction for each next head. The VM starts
from an initial decision or executes a linear initializer. Back edges
are recursive requests, not a pre-selected unrolling. Each completed
head charges exactly one unit, including a head that returns an error.
A blocked instruction contributes no fabricated return value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Flow.LinearRecurrence
open Flow.Linear (Code effect)
open Flow (Runs)
variable {S A I O : Type}


abbrev Decision (O I : Type) := Sum O I
abbrev Step (S I O : Type) := I → Code S (Decision O I)
abbrev Receipt (O : Type) := Nat × O
abbrev Task (S I O : Type) := Plan S I (Receipt O)

def whole : Linear.Projection S S :=
  Linear.projection id (fun _ t => t) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ _ => rfl)

def embed (x : Code S A) : Task S I O A := Linear.Port.includeCode whole x

theorem embed_iff {m : System S I (Receipt O)} {x : Code S A}
    {s t : S} {a : A} : Runs m (embed x) s a t ↔ effect x s = some (a,t) := by
  rw [embed,Linear.Port.runs]
  constructor
  · rintro ⟨u,hit,rfl⟩; exact hit
  · exact fun hit => ⟨t,hit,rfl⟩

def resume : Decision O I → Task S I O (Receipt O)
  | .inl out => .done (0,out)
  | .inr i => .send i

def issue (step : Step S I O) : Expansion S I (Receipt O) :=
  fun i => (embed (step i)).bind fun next =>
    (resume next).bind fun tail => .done (tail.1+1,tail.2)

def start (init : Code S (Decision O I)) : Task S I O (Receipt O) :=
  (embed init).bind resume

abbrev Trace (step : Step S I O) (task : Task S I O (Receipt O))
    (s : S) (n : Nat) (out : O) (t : S) :=
  VM.Trace (issue step) (VM.start task s) (VM.start (.done (n,out)) t)

inductive Path (step : Step S I O) : Decision O I → S → Nat → O → S → Prop where
  | done {out s} : Path step (.inl out) s 0 out s
  | next {i s q u n out t} : effect (step i) s = some (q,u) →
      Path step q u n out t → Path step (.inr i) s (n+1) out t

variable {step : Step S I O} {init : Code S (Decision O I)}
  {s t u : S} {q : Decision O I} {i : I} {n : Nat} {out : O}

theorem issue_iff :
    Trace step (resume (.inr i)) s n out t ↔
      ∃ next u count, effect (step i) s = some (next,u) ∧
        Trace step (resume next) u count out t ∧ n = count+1 := by
  rw [Trace,VM.execution_iff,resume,Runs.send_iff]
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨next,u,begin,tail⟩ := Runs.bind_iff.mp h
    obtain ⟨⟨k,v⟩,w,ran,done⟩ := Runs.bind_iff.mp tail
    cases done
    exact ⟨next,u,k,embed_iff.mp begin,VM.execution_iff.mpr ran,rfl⟩
  · rintro ⟨next,u,count,hit,tail,rfl⟩
    exact ⟨trivial,Runs.bind_iff.mpr ⟨next,u,embed_iff.mpr hit,
      Runs.bind_iff.mpr ⟨(count,out),t,VM.execution_iff.mp tail,.done⟩⟩⟩

theorem resume_iff : Trace step (resume q) s n out t ↔ Path step q s n out t := by
  constructor
  · induction n generalizing s q with
    | zero =>
      cases q with
      | inl o =>
        rw [Trace,VM.execution_iff,resume]
        intro h; cases h; exact .done
      | inr i =>
        intro h
        obtain ⟨_,_,_,_,_,eq⟩ := issue_iff.mp h
        cases eq
    | succ n ih =>
      cases q with
      | inl o =>
        rw [Trace,VM.execution_iff,resume]
        intro h; cases h
      | inr i =>
        intro h
        obtain ⟨next,u,k,hit,tail,eq⟩ := issue_iff.mp h
        cases eq
        exact .next hit (ih tail)
  · intro h
    induction h with
    | done => exact VM.execution_iff.mpr .done
    | next hit _ ih => exact issue_iff.mpr ⟨_,_,_,hit,ih,rfl⟩

theorem start_iff :
    Trace step (start init) s n out t ↔
      ∃ next u, effect init s = some (next,u) ∧ Path step next u n out t := by
  rw [Trace,VM.execution_iff,start,Runs.bind_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr embed_iff (VM.execution_iff.symm.trans resume_iff)

end JsProof.Flow.LinearRecurrence
