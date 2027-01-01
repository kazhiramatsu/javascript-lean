import FlowCounterSegment

/-!
The product VM executes all loop operations, from the initial declaration
through the last failed comparison. Arbitrary segment boundaries preserve
both state components. Statement-specific refinements may retain stronger
obligations than the executable operations alone.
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

variable {code : Body S} {op : Transition S}

def does (code : Body S) : Transition S := fun i s t => Trace (code i) s () t

def iteration (strict : Bool) (k : Key) (limit : Nat) (code : Body S) (i : Nat) :
    Code (Env × S) Unit :=
  seq (left (test strict k limit i true)) (seq (right (code i)) (left (tick strict k i)))

theorem iteration_iff :
    Trace (iteration strict k limit code i) (e,s) () (f,t) ↔
    Trace (test strict k limit i true) e () e ∧ does code i s t ∧ Trace (tick strict k i) e () f := by
  rw [iteration,seq_iff]
  constructor
  · rintro ⟨⟨_,_⟩,pre,rest⟩
    obtain ⟨check,rfl⟩ := left_iff.mp pre
    cases (test_iff.mp check).2.2
    obtain ⟨⟨_,_⟩,body,post⟩ := seq_iff.mp rest
    obtain ⟨rfl,run⟩ := right_iff.mp body
    obtain ⟨set,rfl⟩ := left_iff.mp post
    exact ⟨check,run,set⟩
  · rintro ⟨check,run,set⟩
    exact ⟨(e,s),left_iff.mpr ⟨check,rfl⟩,seq_iff.mpr
      ⟨(e,t),right_iff.mpr ⟨rfl,run⟩,left_iff.mpr ⟨set,rfl⟩⟩⟩

def fragment (strict : Bool) (k : Key) (limit : Nat) (code : Body S)
    (i n : Nat) : Code (Env × S) Unit :=
  Series.compile (iteration strict k limit code) (List.range' i n)

theorem fragment_iff :
    Trace (fragment strict k limit code i n) (e,s) () (f,t) ↔
    Segment strict k limit (does code) i n e s f t := by
  induction n generalizing e s i with
  | zero =>
    rw [fragment,List.range'_zero,trace_iff,Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun yes => by cases yes;rfl⟩
  | succ n ih =>
    rw [fragment,List.range'_succ,trace_iff,Series.cons]
    constructor
    · rintro ⟨⟨mid,u⟩,one,tail⟩
      obtain ⟨pre,body,post⟩ := iteration_iff.mp (trace_iff.mpr one)
      exact .cons pre body post (ih.mp (trace_iff.mpr tail))
    · intro yes
      cases yes with
      | cons pre body post rest =>
        exact ⟨(_,_),trace_iff.mp (iteration_iff.mpr ⟨pre,body,post⟩),
          trace_iff.mp (ih.mpr rest)⟩

theorem append :
    Trace (fragment strict k limit code i (n+m)) (e,s) () (f,t) ↔
    ∃ d u, Trace (fragment strict k limit code i n) (e,s) () (d,u) ∧
      Trace (fragment strict k limit code (i+n) m) (d,u) () (f,t) := by
  rw [fragment_iff,Segment.append]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr fragment_iff.symm fragment_iff.symm

def loop (strict : Bool) (k : Key) (limit : Nat) (code : Body S)
    (i n : Nat) : Code (Env × S) Unit :=
  seq (fragment strict k limit code i n) (left (test strict k limit (i+n) false))

theorem loop_iff :
    Trace (loop strict k limit code i n) (e,s) () (f,t) ↔
      Closed strict k limit (does code) i n e s f t := by
  rw [loop,seq_iff]
  constructor
  · rintro ⟨⟨mid,u⟩,steps,last⟩
    obtain ⟨stop,rfl⟩ := left_iff.mp last
    cases (test_iff.mp stop).2.2
    exact ⟨fragment_iff.mp steps,stop⟩
  · exact fun ⟨steps,stop⟩ => ⟨(f,t),fragment_iff.mpr steps,left_iff.mpr ⟨stop,rfl⟩⟩

theorem executes_iff :
    (∃ n, Trace (loop strict k limit code i n) (e,s) () (f,t)) ↔
    CountedLoop.Runs strict k limit (does code) i e s f t :=
  (exists_congr fun _ => loop_iff).trans closed_iff

def program (strict : Bool) (k : Key) (limit : Nat) (code : Body S)
    (i n : Nat) : Code (Env × S) Unit :=
  seq (left (declare strict k i)) (loop strict k limit code i n)

theorem program_iff :
    Trace (program strict k limit code i n) (e,s) () (f,t) ↔
    ∃ d, CountedLoop.Declared e k strict i d ∧ Closed strict k limit (does code) i n d s f t := by
  rw [program,seq_iff]
  constructor
  · rintro ⟨⟨_,_⟩,head,tail⟩
    obtain ⟨decl,rfl⟩ := left_iff.mp head
    exact ⟨_,declare_iff.mp decl,loop_iff.mp tail⟩
  · rintro ⟨d,decl,tail⟩
    exact ⟨(d,s),left_iff.mpr ⟨declare_iff.mpr decl,rfl⟩,loop_iff.mpr tail⟩

theorem project (supply : ∀ {i s t}, op i s t → Trace (code i) s () t)
    (decl : Trace (declare strict k i) e () d) (run : Closed strict k limit op i n d s f t) :
    Trace (program strict k limit code i n) (e,s) () (f,t) :=
  program_iff.mpr ⟨d,declare_iff.mp decl,run.1.map supply,run.2⟩

end JsProof.Flow.Counter
