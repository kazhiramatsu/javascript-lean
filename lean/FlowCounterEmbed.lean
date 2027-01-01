import FlowSeries
import ObjectCountedLoop

/-!
Project a closed plan into one component of a product state. Each read and
write is retained. Counter actions cannot touch the body state, and body
actions cannot change the counter, even at intermediate boundaries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Flow.Counter
open Objects
open TopLevel (Env)
open Objects.CountedLoop (value Increment)
variable {S W A B : Type} {s t u : S} {a : A} {b : B}
  {e f d : Env} {strict : Bool} {k : Key} {i n m limit : Nat}

abbrev Code (S A : Type) := Plan S Empty Unit A
abbrev expansion {S : Type} : Expansion S Empty Unit := Empty.elim
abbrev system {S : Type} := plain (expansion (S := S))
abbrev Body (S : Type) := Nat → Code S Unit

def Trace (op : Code S A) (s : S) (a : A) (t : S) : Prop :=
  VM.Trace expansion (VM.start op s) (VM.start (.done a) t)

variable {op : Code S A} {next : A → Code S B}

theorem trace_iff : Trace op s a t ↔ Runs system op s a t := VM.execution_iff

theorem bind_iff : Trace (op.bind next) s b t ↔
    ∃ a u, Trace op s a u ∧ Trace (next a) u b t := by
  rw [trace_iff,Runs.bind_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr trace_iff.symm trace_iff.symm

def seq (first : Code S Unit) (second : Code S A) : Code S A :=
  first.bind fun _ => second

theorem seq_iff {first : Code S Unit} : Trace (seq first op) s a t ↔
    ∃ u, Trace first s () u ∧ Trace op u a t := by
  rw [seq,bind_iff]
  exact ⟨fun ⟨⟨⟩,_,p,q⟩ => ⟨_,p,q⟩,fun ⟨_,p,q⟩ => ⟨(),_,p,q⟩⟩

def embed (get : W → S) (put : S → W) : Code S A → Code W A
  | .done a => .done a
  | .blocked msg => .blocked msg
  | .read f => .read fun w => embed get put (f (get w))
  | .write s op => .write (put s) (embed get put op)
  | .request q _ => nomatch q

theorem embed_iff (get : W → S) (put : S → W) (h : ∀ s, get (put s) = s)
    {out : W} : Trace (embed get put op) (put s) a out ↔ ∃ t, Trace op s a t ∧ put t = out := by
  rw [trace_iff]
  refine Iff.trans ?_ (exists_congr fun _ => and_congr trace_iff.symm Iff.rfl)
  induction op generalizing s with
  | done b =>
    rw [embed,Runs.done_iff]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨_,.done,rfl⟩
    · rintro ⟨_,ran,eq⟩; cases ran; exact ⟨rfl,eq⟩
  | blocked => exact ⟨fun bad => (by rw [embed] at bad; cases bad),fun ⟨_,bad,_⟩ => by cases bad⟩
  | read f ih =>
    rw [embed,Runs.read_iff,h,ih]
    exact exists_congr fun _ => and_congr Runs.read_iff.symm Iff.rfl
  | write x y ih =>
    rw [embed,Runs.write_iff,ih]
    exact exists_congr fun _ => and_congr Runs.write_iff.symm Iff.rfl
  | request q => cases q

def left (op : Code Env A) : Code (Env × S) A :=
  .read fun x => embed Prod.fst (fun e => (e,x.2)) op

def right (op : Code S A) : Code (Env × S) A :=
  .read fun x => embed Prod.snd (fun s => (x.1,s)) op

theorem left_iff {op : Code Env A} : Trace (left op) (e,s) a (f,t) ↔
    Trace op e a f ∧ s = t := by
  rw [left,trace_iff,Runs.read_iff,← trace_iff,
    embed_iff Prod.fst (fun env => (env,s)) (fun _ => rfl) (s:=e)]
  constructor
  · rintro ⟨_,yes,eq⟩; cases eq; exact ⟨yes,rfl⟩
  · rintro ⟨yes,rfl⟩; exact ⟨_,yes,rfl⟩

theorem right_iff : Trace (right op) (e,s) a (f,t) ↔ e = f ∧ Trace op s a t := by
  rw [right,trace_iff,Runs.read_iff,← trace_iff,
    embed_iff Prod.snd (fun z => (e,z)) (fun _ => rfl) (s:=s)]
  constructor
  · rintro ⟨_,yes,eq⟩; cases eq; exact ⟨rfl,yes⟩
  · rintro ⟨rfl,yes⟩; exact ⟨_,yes,rfl⟩

end JsProof.Flow.Counter
