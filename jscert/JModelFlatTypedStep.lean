import JModelFlatEach
import Test262ArrayFlatTyped

/-!
For each direct typed receiver, the allocation supplies the buffer
witness used by the indexed reads. The poisoned constructor would throw
on this very receiver, but an ordinary array species is selected for all
lengths. The prototype walk starts at the returned identity.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.FlatTyped
open Test262 ArraySegment
open Test262.ArrayFlatTyped
open IteratorCells (Memory)
open GeneratorMeta (unpack guarded)
variable {h z : Memory} {a : ArrayFlatTyped.Attempt} {i f j : Nat}

def prepareAccess (i f : Nat) (t : Memory) : Option Memory := do
  guard (decide (f ≠ lengthFn))
  let g ← ArrayFlatLike.enter t
  guard (disjoint g i)
  return g

def Admitted (a : ArrayFlatTyped.Attempt) (i f : Nat) (t g : Memory) :=
  (∀ buf, Physical a.input i buf → Access (a.site i f) buf) ∧
  (a.site i f).calls f (.object i) [] g = (.throwValue (.primitive (.text a.poison)),g) ∧
  ArrayFlatLike.Entered t g ∧ (∀ n, Objects.ArraySpecies.create ArrayFlat.species g i n =
    ArrayFlat.species.fresh g n)

theorem admitted (ok : prepareAccess i f h = some z) : Admitted a i f h z := by
  obtain ⟨_,different,ok⟩ := unpack ok
  obtain ⟨g,enter,ok⟩ := unpack ok
  obtain ⟨_,apart,ok⟩ := unpack ok
  cases ok
  exact ⟨fun _ image => access image _ _,blocked (a.site i f) z
    (of_decide_eq_true (guarded different)),ArrayFlatLike.entered enter,skipped (guarded apart)⟩

def walk (a : ArrayFlatTyped.Attempt) (j : Nat) (z : Memory) : Option Memory := do
  guard (ArrayThis.checkedField z ctorId dataProto (.object typedProto))
  let b ← Objects.Lineage.contains z j typedProto
  guard (decide (b = a.typed))
  return z

def Walked (a : ArrayFlatTyped.Attempt) (j : Nat) (h z : Memory) :=
  h = z ∧ ArrayFlat.Reads z ctorId dataProto (.object typedProto) ∧
    (a.typed = true ↔ Objects.Reach z j typedProto)

theorem walked (ok : walk a j h = some z) : Walked a j h z := by
  obtain ⟨_,ctor,ok⟩ := unpack ok
  obtain ⟨b,seen,ok⟩ := unpack ok
  obtain ⟨_,result,ok⟩ := unpack ok
  cases ok
  have eq := of_decide_eq_true (guarded result)
  subst b
  exact ⟨rfl,ArrayThis.checked_get (guarded ctor),Objects.Lineage.contains_iff seen⟩

def readback (a : ArrayFlatTyped.Attempt) (j : Nat) : Part Memory :=
  thenNext (FlatEach.inspectArray j a.want) (update (walk a j) (Walked a j) (fun ok => walked ok))

def scan (a : ArrayFlatTyped.Attempt) (i f : Nat) : Part Memory :=
  FlatEach.returned (a.site i f).run
    (fun g => Objects.ArrayFlat.Executes (a.site i f).ops 32 1 g (ArrayFlatLike.request i))
    (fun ok => Objects.ArrayFlat.invoke_iff.mp ok) (readback a)

def direct (a : ArrayFlatTyped.Attempt) : Part Memory :=
  deliver (fun h => ArrayFlatTyped.allocate h a.input)
    (fun h => Allocated h a.input) (fun ok => allocated ok) fun i =>
  deliver (fun u => poisonCtor u i) (fun u => Poisoned u i) (fun ok => poisoned ok) fun f =>
  thenNext (update (prepareAccess i f) (Admitted a i f) (fun ok => admitted ok)) (scan a i f)

theorem direct_iff : (direct a).seen h z ↔ a.Done h z := by
  constructor
  · rintro ⟨i,u,view,f,t,poison,g,⟨reads,blocked,entry,skip⟩,rest⟩
    obtain ⟨j,w,hit,ok,_,observed,rfl,proto,reach⟩ := FlatEach.returned_iff.mp rest
    exact ⟨i,u,f,t,g,j,w,view,poison,reads,blocked,entry,skip,hit,ok,observed,proto,reach⟩
  · rintro ⟨i,u,f,t,g,j,w,view,poison,reads,blocked,entry,skip,hit,ok,observed,proto,reach⟩
    exact ⟨i,u,view,f,t,poison,g,⟨reads,blocked,entry,skip⟩,
      FlatEach.returned_iff.mpr ⟨j,w,hit,ok,z,observed,rfl,proto,reach⟩⟩

theorem direct_run : (direct a).run h = a.run h := by
  change (do let (i,u) ← ArrayFlatTyped.allocate h a.input
             let (f,t) ← poisonCtor u i
             let g ← prepareAccess i f t
             (scan a i f).run g) = _
  unfold ArrayFlatTyped.Attempt.run
  cases ArrayFlatTyped.allocate h a.input with
  | none => rfl
  | some pair =>
    obtain ⟨i,u⟩ := pair
    dsimp only [Option.bind,bind,Bind.bind]
    cases poisonCtor u i with
    | none => rfl
    | some pair =>
      obtain ⟨f,t⟩ := pair
      dsimp only [prepareAccess,Option.bind,bind,Bind.bind]
      cases (guard (decide (f ≠ lengthFn)) : Option Unit) with
      | none => rfl
      | some v =>
        cases ArrayFlatLike.enter t with
        | none => rfl
        | some g =>
          dsimp only
          cases (guard (disjoint g i) : Option Unit) with
          | none => rfl
          | some _ => exact FlatEach.returned_run

end JsProof.JSCert.Registered.FlatTyped
