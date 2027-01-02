import JSourcePipeCreate

/-! Each successful creation consumes exactly two slots. The resulting
function locations are distinct and the entire row of closures remains
resident after the last allocation.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipe
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {ps qs : List Package} {p : Package} {i j n : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {subject v : Flow.Val}
variable {cfg : Input} {st mid post : St} {caller : Ctx} {recv : E .t_value}
  {fn : Ref} {fns : List Ref} {s t u : T} {out : E .t_out}

structure Loaded (cfg : Input) (st : St) (n : Nat) (ps : List Package) (post : St) : Prop where
  initial : Allocation st.val n
  final : Allocation post.val (n + 2 * ps.length)
  valid : Basis post.val
  growth : Later st.val post.val
  objects : Preserved st.val post.val
  environments : post.val.atN 1 = st.val.atN 1
  resident : Resident post.val (locations n ps.length) ps
  exact : ∀ caller fns after, Creates cfg caller st ps fns after ↔
    fns = locations n ps.length ∧ after = post

theorem load (cfg : Input) (valid : Basis st.val) (counter : Allocation st.val n) (ps : List Package) :
    ∃ post, Loaded cfg st n ps post := by
  induction ps generalizing st n with
  | nil =>
    refine ⟨st,counter,counter,valid,.refl _,fun _ _ => rfl,rfl,.nil,fun caller fns after => ?_⟩
    constructor
    · intro rows
      cases rows
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact .nil _
  | cons p ps ih =>
    obtain ⟨b⟩ := create valid counter p
    have basis' := valid.later b.keeps.sound b.keeps.later
    obtain ⟨post,tail⟩ := ih basis' b.nextIndex
    have preserved : Preserved st.val b.result.val := fun _ live => b.unchanged live
    have head : Body b.result.val (WithStmt.pointer n) p := b.slots
    refine ⟨post,counter,?_,tail.valid,b.keeps.later.trans tail.growth,preserved.trans tail.objects,
      tail.environments.trans b.keeps.environments,
      .cons (head.preserve tail.objects) tail.resident,fun caller fns after => ?_⟩
    · rw [List.length_cons,show n + 2 * (ps.length + 1) = n + 2 + 2 * ps.length by omega]
      exact tail.final
    · rw [Creates.cons_iff b,List.length_cons,locations_cons]
      constructor
      · rintro ⟨rest,rfl,more⟩
        obtain ⟨rfl,rfl⟩ := (tail.exact _ _ _).mp more
        exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨_,rfl,(tail.exact _ _ _).mpr ⟨rfl,rfl⟩⟩

theorem Loaded.creates (h : Loaded cfg st n ps post) (caller : Ctx) :
    Creates cfg caller st ps (locations n ps.length) post :=
  (h.exact _ _ _).mpr ⟨rfl,rfl⟩

theorem Loaded.distinct (h : Loaded cfg st n ps post)
    (run : Creates cfg caller st ps fns mid) : fns.Nodup := by
  rw [((h.exact _ _ _).mp run).1]
  exact distinct_locations _ _

theorem Loaded.unique (a : Loaded cfg st n ps post) (b : Loaded cfg st n ps mid) :
    post = mid :=
  ((b.exact _ _ _).mp (a.creates Binding.caller)).2

theorem initial (cfg : Input) (ps : List Package) :
    ∃ n post, Loaded cfg F.state_initial_0 n ps post := by
  obtain ⟨n,counter⟩ := initial_typed_state.allocation
  exact ⟨n,load cfg basis counter ps⟩

end JsProof.JSCert.Source.Pipe

#print axioms JsProof.JSCert.Source.Pipe.load
#print axioms JsProof.JSCert.Source.Pipe.Loaded.creates
#print axioms JsProof.JSCert.Source.Pipe.Loaded.distinct
#print axioms JsProof.JSCert.Source.Pipe.Loaded.unique
#print axioms JsProof.JSCert.Source.Pipe.initial
