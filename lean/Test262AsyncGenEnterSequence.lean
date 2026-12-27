import Test262AsyncGenEnterStep

/-!
Unbounded sequences of calls. Each invocation re-reads the
function's current own slot. Later writes cannot mutate an already
allocated iterator. The trace records distinct fresh object identities
and their retained suspension and prototype observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncGenEnter
open Objects
open GeneratorMeta (V Store)

def Source.Reset (src : Source) : Prop :=
  ∀ g : Factory, ∀ old, fromConstructor g.family g.source (src.value old) = g.defaultProto

def applyAll (g : Factory) (h : Store) :
    List Source → Option (List Observation × Store)
  | [] => some ([],h)
  | src :: rest => do
    let (x,t) ← invoke g h src
    let (xs,u) ← applyAll g t rest
    return (x :: xs,u)

/-- The relation retains the function slot, chosen value, allocation
id and a frame condition at every intermediate heap. -/
inductive Trace (g : Factory) :
    Store → V → List Source → List Observation → Store → Prop
  | done (live : Writable h v) : Trace g h v [] [] h
  | next {h old t u src tail xs} (ready : Writable h old)
      (write : Writable t (src.value old))
      (step : invoke g h src = some (expected g src (src.value old) h.nodes.length,t))
      (frame : Advanced h t (fromConstructor g.family g.source (src.value old)))
      (rest : Trace g t (src.value old) tail xs u) :
      Trace g h old (src :: tail)
        (expected g src (src.value old) h.nodes.length :: xs) u

variable {g : Factory} {h t : Store} {old : V} {srcs : List Source} {xs : List Observation}

theorem total (g : Factory) (ready : Writable h old) (srcs : List Source) :
    ∃ xs t, Trace g h old srcs xs t := by
  induction srcs generalizing h old with
  | nil => exact ⟨[],h,.done ready⟩
  | cons s ss ih =>
    obtain ⟨u,run,live,advanced⟩ := invoke_exact ready g s
    obtain ⟨ys,out,tail⟩ := ih live
    exact ⟨_,out,.next ready live run advanced tail⟩

theorem Trace.replay (run : Trace g h old srcs xs t) :
    applyAll g h srcs = some (xs,t) := by
  induction run with
  | done => rfl
  | next _ _ invoke _ _ ih =>
    rw [applyAll,invoke]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [ih]
    rfl

theorem trace_iff (ready : Writable h old) :
    Trace g h old srcs xs t ↔ applyAll g h srcs = some (xs,t) := by
  refine ⟨Trace.replay,?_⟩
  intro run
  obtain ⟨ys,u,history⟩ := total g ready srcs
  cases Option.some.inj (run.symm.trans history.replay)
  exact history

theorem Trace.length (run : Trace g h old srcs xs t) :
    xs.length = srcs.length ∧ t.nodes.length = h.nodes.length + srcs.length := by
  induction run with
  | done => exact ⟨rfl,rfl⟩
  | @next h _ u _ _ ss _ _ _ _ frame _ ih =>
    refine ⟨congrArg Nat.succ ih.1,?_⟩
    rw [ih.2,frame.length,List.length_cons,Nat.add_assoc,Nat.add_comm 1 ss.length]

theorem Trace.frame (run : Trace g h old srcs xs t) {id o}
    (ne : id ≠ functionId) (present : h.node id = some o) : t.node id = some o := by
  induction run with
  | done => exact present
  | next _ _ _ frame _ ih => exact ih (frame.preserve id ne _ present)

theorem Trace.newer (run : Trace g h old srcs xs t) {x} (found : x ∈ xs) :
    h.nodes.length ≤ x.id := by
  induction run with
  | done => cases found
  | next _ _ _ frame _ ih =>
    cases found with
    | head => exact Nat.le_refl _
    | tail _ member =>
      have larger := ih member
      rw [frame.length] at larger
      exact Nat.le_of_succ_le larger

theorem id_mem {i : ObjectId} (hit : i ∈ xs.map Observation.id) :
    ∃ x ∈ xs, x.id = i := by
  induction xs with
  | nil => cases hit
  | cons a rest ih =>
    cases hit with
    | head => exact ⟨a,.head _,rfl⟩
    | tail _ member =>
      obtain ⟨x,found,eq⟩ := ih member
      exact ⟨x,.tail _ found,eq⟩

theorem Trace.unique (run : Trace g h old srcs xs t) : (xs.map Observation.id).Nodup := by
  induction run with
  | done => exact .nil
  | @next h _ u _ src _ ys _ _ _ frame rest ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro duplicate
    obtain ⟨x,hit,eq⟩ := id_mem duplicate
    have newer := rest.newer hit
    change x.id = h.nodes.length at eq
    rw [eq,frame.length] at newer
    exact Nat.not_succ_le_self _ newer

theorem Trace.retained (run : Trace g h old srcs xs t) {x} (hit : x ∈ xs) :
    t.node x.id = some (instanceObject x.parent) ∧ x.suspension = initial g.family := by
  induction run with
  | done => cases hit
  | @next h _ _ _ _ _ _ ready _ _ frame rest ih =>
    cases hit with
    | head =>
      obtain ⟨f,present,_⟩ := ready
      exact ⟨rest.frame (Nat.ne_of_gt (Heap.node_lt present)) frame.installed,rfl⟩
    | tail _ member => exact ih member

theorem Trace.fallback (run : Trace g h old srcs xs t)
    (reset : ∀ src ∈ srcs, src.Reset) {x} (hit : x ∈ xs) :
    x.parent = g.defaultProto := by
  induction run with
  | done => cases hit
  | @next _ old _ _ src _ _ _ _ _ _ _ ih =>
    cases hit with
    | head => exact reset src (.head _) g old
    | tail _ member => exact ih (fun s hu => reset s (.tail _ hu)) member

end JsProof.Test262.AsyncGenEnter
