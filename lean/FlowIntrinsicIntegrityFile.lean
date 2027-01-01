import FlowIntrinsicIntegrityUse
import Test262IntrinsicIntegrityWitness

/-!
Connect the source-bound integrity tests to the heap machine. Retain
the final heap that the original Ran witness hides, including the
unrelated heap slots and the caller's extra state. Strict and non-strict
Script wrappers share the same declared writable slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicIntegrityComposition
open Objects IntrinsicIntegrity IntrinsicPlans
open IntrinsicOwn (Reads HasSlot Published slot)
open GeneratorMeta (V key flag)
open Flow (Runs)
open Flow.ObjectEffect (normal lift normal_iff)
open Objects.Integrity (Ops ordinary)
variable {S : Type} {sys : Machine S} {h t u : Heap S} {i gl j : ObjectId}
  {k : Key} {v x : V} {p : IntrinsicIntegrity.Program} {subj : Subject}
  {api : API} {usage : Use} {ops : Ops S} {b : Bool}

def program (gl : ObjectId) (p : IntrinsicIntegrity.Program) : Code S Unit :=
  (target gl p.subject).bind fun v => follow gl p.api v p.use

theorem program_iff (path : Resolved h gl p.subject v) (live : Live h v)
    (vars : Declared h gl p.use) :
    Trace (program gl p) h () t ↔ Ran h gl p.api v p.use ∧ Post gl v h t p.use := by
  rw [trace_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,start,body⟩
    obtain ⟨actual,rfl⟩ := target_iff.mp start
    cases resolved_unique path actual
    exact (follow_iff live vars).mp body
  · exact fun result =>
      ⟨_,_,target_iff.mpr ⟨path,rfl⟩,(follow_iff live vars).mpr result⟩

theorem appended {A : Type} {a : A} {next : Code S A}
    (path : Resolved h gl p.subject v) (live : Live h v) (vars : Declared h gl p.use) :
    Trace (seq (program gl p) next) h a u ↔
      Ran h gl p.api v p.use ∧ ∃ t, Post gl v h t p.use ∧ Trace next t a u := by
  rw [trace_seq]
  constructor
  · rintro ⟨t,first,last⟩
    obtain ⟨seen,post⟩ := (program_iff path live vars).mp first
    exact ⟨seen,t,post,last⟩
  · rintro ⟨seen,_,post,last⟩
    exact ⟨_,(program_iff path live vars).mpr ⟨seen,post⟩,last⟩

theorem frame (post : Post gl v h t usage) :
    t.extra = h.extra ∧ (∀ j o, j ≠ gl → h.node j = some o → t.node j = some o) ∧
    ∀ i q d, (∀ name, usage.binding = some name → q ≠ key name) →
      HasSlot h i q d → HasSlot t i q d := by
  cases usage with
  | truth | same =>
    change h = t at post
    cases post
    exact ⟨rfl,fun _ _ _ => id,fun _ _ _ _ => id⟩
  | alias name _ | store name _ =>
    exact ⟨Published.extra post,fun _ _ => Published.frame post,
      fun _ _ _ away => Published.retained post (away name rfl)⟩

def Universal (p : IntrinsicIntegrity.Program) :=
  ∀ (S : Type) (h : Heap S) (gl : ObjectId) (v : V),
    Resolved h gl p.subject v → Live h v → Declared h gl p.use →
      ∃ t, Trace (program gl p) h () t ∧ Post gl v h t p.use ∧
        ∀ u, Trace (program gl p) h () u → u = t

theorem execution_iff : Universal p ↔ p.Executes := by
  constructor
  · intro all S h gl v path live vars
    obtain ⟨_,start,_⟩ := all S h gl v path live vars
    exact ((program_iff path live vars).mp start).1
  · intro all S h gl v path live vars
    have ran := all S h gl v path live vars
    obtain ⟨t,post⟩ := terminal ran
    have ex := (program_iff path live vars).mpr ⟨ran,post⟩
    exact ⟨t,ex,post,fun _ alt => (unique alt ex).2⟩

def Success (p : IntrinsicIntegrity.Program) :=
  p.admissible = true ∧ p.answer = p.use.expected ∧ Universal p

theorem success_iff : Success p ↔ p.Success :=
  and_congr_right' (and_congr_right' execution_iff)

theorem realized (ok : Success p) :
    ∃ v t, Resolved (exampleHeap p) 0 p.subject v ∧ Live (exampleHeap p) v ∧
      Declared (exampleHeap p) 0 p.use ∧ Trace (program 0 p) (exampleHeap p) () t ∧
      Post 0 v (exampleHeap p) t p.use := by
  obtain ⟨v,path,live⟩ := IntrinsicIntegrity.inhabited p
  have vars := example_vars ok.1
  obtain ⟨t,ran,post,_⟩ := ok.2.2 Unit _ 0 v path live vars
  exact ⟨v,t,path,live,vars,ran,post⟩

theorem check_iff : p.check = true ↔ Success p :=
  IntrinsicIntegrity.check_iff.trans success_iff.symm

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Success p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ IntrinsicIntegrity.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right' (and_congr_right' success_iff)

theorem pass {src header body : String} {ts : Tokens} {p : IntrinsicIntegrity.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩

end JsProof.Test262.IntrinsicIntegrityComposition
