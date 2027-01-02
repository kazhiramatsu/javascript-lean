import JModelFlatTypedStep

/-!
The first call on a list of nested objects fixes their identities. The
wrapped receiver then uses the same objects and heap, including the
self-referential getter and the element with a throwing length getter.
The result must differ from the receiver.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.FlatTyped
open Test262 ArraySegment
open Test262.ArrayFlatTyped
open IteratorCells (Memory)
variable {z : Memory}

def Calls (p : Nested) (f : ArrayFlatTyped.Frame) (i g : Nat) :=
  (∀ h, p.calls f i g g (.object i) [] h = (.normal (.object i),h)) ∧
  (∀ h, p.calls f i g ArrayFlatLike.poison (.object f.last) [] h =
    (.throwValue (.primitive (.text p.poison)),h))

def inspectWrapped (p : Nested) (f : ArrayFlatTyped.Frame) (i g : Nat) : Part Memory :=
  FlatEach.returned
    (fun t => Objects.ArrayFlat.invoke (p.ops f i g) 32 1 t (ArrayFlatLike.request i))
    (fun t => Objects.ArrayFlat.Executes (p.ops f i g) 32 1 t (ArrayFlatLike.request i))
    (fun ok => Objects.ArrayFlat.invoke_iff.mp ok) fun j =>
    update (fun k => p.finish k f i j) (fun k => p.Finished k f i j) (fun ok => finished ok)

def wrap (p : Nested) (f : ArrayFlatTyped.Frame) : Part Memory :=
  deliver (fun z => let (i,g,u) := f.wrap p.count z; some ((i,g),u))
    (fun z pair u => f.wrap p.count z = (pair.1,pair.2,u))
    (by
      intro z pair u eq
      obtain ⟨i,g⟩ := pair
      have same := Option.some.inj eq
      exact congrArg (fun x : (Nat × Nat) × Memory => (x.1.1,x.1.2,x.2)) same)
    fun (i,g) =>
      gate (fun _ => decide (g ≠ ArrayFlatLike.poison)) (fun _ => Calls p f i g)
        (fun ok => ⟨self_get p f i g,denied p f (of_decide_eq_true ok)⟩)
        (thenNext FlatEach.entry (inspectWrapped p f i g))

def nested (p : Nested) : Part Memory :=
  deliver (fun _ => p.setup) (fun _ => p.Setup) (fun ok => setup_ok ok) fun f =>
  thenNext (update (p.original f) (p.Original f) (fun ok => original_ok ok)) (wrap p f)

theorem nested_iff {p} : (nested p).seen initial z ↔ p.Done z := by
  constructor
  · rintro ⟨f,h,made,u,first,⟨i,g⟩,w,built,⟨read,poison⟩,t,enter,rest⟩
    obtain ⟨j,k,ran,ok,check⟩ := FlatEach.returned_iff.mp rest
    exact ⟨f,h,u,i,g,w,t,j,k,made,first,built,read,poison,enter,ran,ok,check⟩
  · rintro ⟨f,h,u,i,g,w,t,j,k,made,first,built,read,poison,enter,ran,ok,check⟩
    exact ⟨f,h,made,u,first,(i,g),w,built,⟨read,poison⟩,t,enter,
      FlatEach.returned_iff.mpr ⟨j,k,ran,ok,check⟩⟩

theorem wrap_run {p f z} :
    (wrap p f).run z =
      (do let (i,g,u) := f.wrap p.count z
          guard (decide (g ≠ ArrayFlatLike.poison))
          let t ← ArrayFlatLike.enter u
          let (.normal (.object j),k) ←
            Objects.ArrayFlat.invoke (p.ops f i g) 32 1 t (ArrayFlatLike.request i) | none
          guard (decide (k.extra.bad = false))
          p.finish k f i j) := by
  change (do let (i,g,u) := f.wrap p.count z
             guard (decide (g ≠ ArrayFlatLike.poison))
             let t ← ArrayFlatLike.enter u
             (inspectWrapped p f i g).run t) = _
  obtain ⟨i,g,u,eq⟩ : ∃ i g u, f.wrap p.count z = (i,g,u) := ⟨_,_,_,rfl⟩
  rw [eq]
  dsimp only [Option.bind,bind,Bind.bind]
  cases (guard (decide (g ≠ ArrayFlatLike.poison)) : Option Unit) with
  | none => rfl
  | some _ =>
    cases ArrayFlatLike.enter u with
    | none => rfl
    | some _ => exact FlatEach.returned_run

theorem nested_run (p : Nested) : (nested p).run initial = p.run := by
  change (do let (f,h) ← p.setup
             let z ← p.original f h
             (wrap p f).run z) = _
  unfold Nested.run
  cases p.setup with
  | none => rfl
  | some pair =>
    obtain ⟨f,h⟩ := pair
    dsimp only [Option.bind,bind,Bind.bind]
    cases p.original f h with
    | none => rfl
    | some _ => exact wrap_run

def program : ArrayFlatTyped.Program → Part Memory
  | .direct xs => series direct xs
  | .nested p => nested p

theorem observations {p} : (program p).seen initial z ↔ p.Completed z := by
  cases p with
  | direct => exact FlatEach.relation direct_iff
  | nested => exact nested_iff

theorem execution (p) : (program p).run initial = p.run := by
  cases p with
  | direct => exact FlatEach.runner direct_run
  | nested => exact nested_run _

theorem trace {p} : Trace (program p) initial z ↔ p.run = some z := by
  rw [trace_iff,execution]

theorem replay (p : ArrayFlatTyped.Program) (ok : verify p = true) :
    Replay (some initial) (program p) := by
  unfold verify at ok
  cases hit : p.run with
  | none => rw [hit] at ok; cases ok
  | some z =>
    have tr := trace.mpr hit
    exact ⟨_,_,rfl,tr,tr.retains⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {mode : Bool} {src : String} :
    Pass mode src ↔ Accepted sys w lexAll parse mode src
      (fun p => ∃ z, (program p).seen initial z) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => observations.symm

end JsProof.JSCert.Registered.FlatTyped
