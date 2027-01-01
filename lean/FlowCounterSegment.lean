import FlowCounterActions

/-!
An indexed segment carries the body relation at every iteration, including
the initial and final heap. The length is an observation of a terminating
derivation. No arbitrary fuel cut-off or exactness assumption is used.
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

abbrev Transition (S : Type) := CountedLoop.Transition S

inductive Segment (strict : Bool) (k : Key) (limit : Nat) (op : Transition S) :
    Nat → Nat → Env → S → Env → S → Prop where
  | nil {i : Nat} {e : Env} {s : S} : Segment strict k limit op i 0 e s e s
  | cons {i n : Nat} {e d f : Env} {s t u : S} : Trace (test strict k limit i true) e () e →
      op i s t → Trace (tick strict k i) e () d →
      Segment strict k limit op (i+1) n d t f u →
      Segment strict k limit op i (n+1) e s f u

def Closed (strict : Bool) (k : Key) (limit : Nat) (op : Transition S)
    (i n : Nat) (e : Env) (s : S) (f : Env) (t : S) : Prop :=
  Segment strict k limit op i n e s f t ∧ Trace (test strict k limit (i+n) false) f () f

variable {op other : Transition S}

theorem Segment.map (h : ∀ {i s t}, op i s t → other i s t)
    (steps : Segment strict k limit op i n e s f t) : Segment strict k limit other i n e s f t := by
  induction steps with
  | nil => exact .nil
  | cons pre body post _ tail => exact .cons pre (h body) post tail

theorem Segment.congr (h : ∀ {i s t}, op i s t ↔ other i s t) :
    Segment strict k limit op i n e s f t ↔ Segment strict k limit other i n e s f t :=
  ⟨map (fun ok => h.mp ok),map (fun ok => h.mpr ok)⟩

theorem Segment.append :
    Segment strict k limit op i (n+m) e s f t ↔
      ∃ d u, Segment strict k limit op i n e s d u ∧
        Segment strict k limit op (i+n) m d u f t := by
  induction n generalizing i e s with
  | zero =>
    rw [Nat.zero_add,Nat.add_zero]
    constructor
    · intro ok; exact ⟨_,_,.nil,ok⟩
    · rintro ⟨_,_,head,tail⟩; cases head; exact tail
  | succ n ih =>
    rw [Nat.succ_add,Nat.add_succ i n,← Nat.succ_add i n]
    constructor
    · intro ok
      cases ok with
      | cons pre body post rest =>
        obtain ⟨_,_,left,right⟩ := ih.mp rest
        exact ⟨_,_,.cons pre body post left,right⟩
    · rintro ⟨_,_,first,rest⟩
      cases first with
      | cons pre body post left =>
        exact .cons pre body post (ih.mpr ⟨_,_,left,rest⟩)

theorem closed_append :
    Closed strict k limit op i (n+m) e s f t ↔
      ∃ d u, Segment strict k limit op i n e s d u ∧
        Closed strict k limit op (i+n) m d u f t := by
  rw [Closed,Segment.append,← Nat.add_assoc]
  exact ⟨fun ⟨⟨_,_,x,y⟩,z⟩ => ⟨_,_,x,y,z⟩,fun ⟨_,_,x,y,z⟩ => ⟨⟨_,_,x,y⟩,z⟩⟩

theorem closed_sound (run : Closed strict k limit op i n e s f t) :
    CountedLoop.Runs strict k limit op i e s f t := by
  obtain ⟨steps,stop⟩ := run
  induction steps with
  | nil =>
    obtain ⟨read,cmp,_⟩ := test_iff.mp stop
    exact .stop read cmp
  | cons pre body post _ ih =>
    obtain ⟨read,cmp,_⟩ := test_iff.mp pre
    obtain ⟨inc,set⟩ := tick_iff.mp post
    rw [Nat.add_succ,← Nat.succ_add] at stop
    exact .more read cmp body inc set (ih stop)

theorem closed_iff :
    (∃ n, Closed strict k limit op i n e s f t) ↔ CountedLoop.Runs strict k limit op i e s f t := by
  constructor
  · exact fun ⟨_,ok⟩ => closed_sound ok
  · intro run
    induction run with
    | stop read cmp => exact ⟨0,.nil,test_iff.mpr ⟨read,cmp,rfl⟩⟩
    | more read cmp body inc set _ ih =>
      obtain ⟨n,steps,stop⟩ := ih
      refine ⟨n+1,.cons (test_iff.mpr ⟨read,cmp,rfl⟩) body (tick_iff.mpr ⟨inc,set⟩) steps,?_⟩
      rw [Nat.add_succ,← Nat.succ_add]
      exact stop

end JsProof.Flow.Counter
