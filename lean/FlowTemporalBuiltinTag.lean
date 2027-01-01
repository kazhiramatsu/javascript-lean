import FlowTemporalBuiltinObserve

/-!
Object.prototype.toString first computes the fallback tag and then
reads @@toStringTag. A normal lookup with the refusing callback is
equivalent here to the unchanged read for all callbacks, so a custom
getter cannot discharge the universal claim by accident.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBuiltinComposition
open Objects Objects.Temporal TemporalBuiltin
open GeneratorMeta (V key flag)
open IntrinsicOwn (Reads)
open TemporalWorld
open Flow (Runs)

variable {S : Type} {sys : Machine S} {w t : World S} {h : Heap S} {strict b : Bool}
  {global o : Object} {root i j : ObjectId} {calls : IntrinsicType.Callability}
  {ids : Parents} {p : TemporalBuiltin.Program} {q : Query} {v : V}

open Values (Text)

def classify (h : Heap S) (i : ObjectId) : Option (Objects.Completion Bool) :=
  Arrays.classify ⟨fun _ _ => false,fun _ _ => .ordinary⟩ h (.object i) h.nodes.length

def fallback (calls : IntrinsicType.Callability) (i : ObjectId) (b : Bool) : Text :=
  Tagging.builtin b {callable := calls i}

def initialTag (calls : IntrinsicType.Callability) (i : ObjectId) : Code S Text :=
  .read fun w =>
    match classify w.heap i with
    | some (.normal b) => .done (fallback calls i b)
    | _ => .blocked "cannot classify Temporal subject"

theorem initialTag_iff {name : Text} : Runs sys (initialTag calls i) w name t ↔
    ∃ b, classify w.heap i = some (.normal b) ∧ fallback calls i b = name ∧ w = t := by
  rw [initialTag,Runs.read_iff]
  cases hit : classify w.heap i with
  | none => exact ⟨(fun bad => by cases bad),fun ⟨_,bad,_⟩ => by cases bad⟩
  | some out =>
    cases out with
    | normal b =>
      constructor
      · intro ran; cases ran; exact ⟨b,rfl,rfl,rfl⟩
      · rintro ⟨_,eq,rfl,rfl⟩; cases eq; exact .done
    | _ => exact ⟨(fun bad => by cases bad),fun ⟨_,bad,_⟩ => by cases bad⟩

def display (calls : IntrinsicType.Callability) (i : ObjectId) (v : V) : Code S Unit :=
  (initialTag calls i).bind fun original =>
    (TemporalWorld.lookup 3 i Tagging.tagKey).bind fun tag =>
      ensure (decide (Tagging.render original tag = v))

def Display (h : Heap S) (calls : IntrinsicType.Callability) (i : ObjectId) (v : V) : Prop :=
  ∀ r call, Tagging.run (operations r call calls) h (.object i) = some (.normal v,h)

theorem converted (r : Boxing.Realm S) (call : Calls S) :
    Tagging.run (operations r call calls) h (.object i) =
      match classify h i with
      | some .typeError => some (.typeError,h)
      | some (.normal b) =>
        (Objects.get call h i Tagging.tagKey (.object i) 3).map
          (Outcome.map (Tagging.render (fallback calls i b)))
      | _ => none := by
  have hit : Lineage.coerce (operations r call calls).realm h (.object i) =
      some (.normal i,h) := rfl
  rw [Tagging.coerced hit]
  rfl

theorem display_iff : Runs sys (display calls i v) w () t ↔ Display w.heap calls i v ∧ w = t := by
  rw [display,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,init,tail⟩
    obtain ⟨b,cls,rfl,rfl⟩ := initialTag_iff.mp init
    obtain ⟨tag,_,got,test⟩ := Runs.bind_iff.mp tail
    obtain ⟨rd,rfl⟩ := lookup_iff.mp got
    obtain ⟨eq,rfl⟩ := ensure_iff.mp test
    cases of_decide_eq_true eq
    refine ⟨fun r call => ?_,rfl⟩
    rw [converted,cls]
    dsimp only
    rw [get_iff.mp (rd call)]
    rfl
  · rintro ⟨all,rfl⟩
    have ok := all defaultRealm refuse
    rw [converted] at ok
    cases cls : classify w.heap i with
    | none => rw [cls] at ok; cases ok
    | some out =>
      rw [cls] at ok
      cases out with
      | typeError | throwValue => cases ok
      | normal b =>
        dsimp only at ok
        cases rd : Objects.get refuse w.heap i Tagging.tagKey (.object i) 3 with
        | none => rw [rd] at ok; cases ok
        | some pair =>
          rw [rd] at ok
          obtain ⟨result,heap⟩ := pair
          cases result with
          | typeError | throwValue => cases ok
          | normal tag =>
            obtain ⟨_,search,read⟩ := get_iff.mpr rd
            obtain ⟨rfl,any⟩ := read_any read
            cases ok
            exact ⟨_,_,initialTag_iff.mpr ⟨b,cls,rfl,rfl⟩,Runs.bind
              (lookup_iff.mpr ⟨fun c => ⟨_,search,any c⟩,rfl⟩)
              (ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩)⟩

end JsProof.Test262.TemporalBuiltinComposition
