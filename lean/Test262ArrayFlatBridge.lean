import ObjectArrayFlatInvoke
import Test262SpeciesFlatten

/-!
Embedding of the fixed depth species interpreter, with exactly its original
receiver, callback, length and allocation effects. No new heap hypotheses.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlat
open Values Objects


namespace Legacy
open SpeciesScripts

def engine : Objects.ArrayFlat.Ops State := ⟨ops,isArray⟩

def method : Option SpeciesScripts.V → Objects.ArrayFlat.Method
  | none => .flat .undef
  | some f => .flatMap f .undef


private theorem under {A B : Type} {first : Option (Outcome State A)}
    {f g : A → Realm → Option (Outcome State B)}
    (same : ∀ a h, f a h = g a h) :
    Outcome.after first f = (first.bind fun result => Outcome.bind result g) := by
  cases first with
  | none => rfl
  | some pair =>
    obtain ⟨c,h⟩ := pair
    cases c with
    | normal v => exact same v h
    | _ => rfl

theorem walk_eq {f g : Place} (eq : ∀ h pos i x, f h pos i x = g h pos i x)
    (src : ObjectId) (h : Realm) (pos i n : Nat) :
    Objects.ArrayFlat.walk base f src h pos i n = walk g src h pos i n := by
  induction n generalizing h pos i with
  | zero => rfl
  | succ n ih =>
    rw [Objects.ArrayFlat.walk,walk]
    apply under
    intro slot t
    cases slot with
    | none => exact ih _ _ _
    | some x =>
      dsimp only
      rw [eq]
      exact under (fun _ _ => ih _ _ _)

theorem inner_eq (dest src : ObjectId) (h : Realm) (pos len : Nat) :
    Objects.ArrayFlat.descend engine dest budget 1 (.finite 0) src h pos len =
      bounded (place dest) src h pos len := by
  change (if len ≤ budget then
    Objects.ArrayFlat.walk base (place dest) src h pos 0 len else none) = _
  rw [bounded,walk_eq (g:=place dest) (fun _ _ _ _ => rfl)]

theorem expand_eq (dest : ObjectId) (h : Realm) (pos i : Nat) (v : V) :
    Objects.ArrayFlat.expand engine dest (Objects.ArrayFlat.descend engine dest budget 1)
      (.finite 1) h pos i v = expand dest h pos i v := by
  cases v with
  | primitive | symbol => rfl
  | object item =>
    rw [expand]
    apply under (first:=isArray h item)
    intro a t
    cases a with
    | false => rfl
    | true =>
      apply under (first:=measure t item)
      exact fun n u => inner_eq dest item u pos n

def mode : Option SpeciesScripts.V → Option Objects.ArrayFlat.Mapper
  | none => none
  | some f => some ⟨f,.undef⟩


theorem finish_eq (dest src : ObjectId) (h : Realm) (len : Nat) (cb : Option V) :
    Objects.ArrayFlat.finish engine budget 1 src len ⟨.finite 1,mode cb⟩ dest h =
      (bounded (mapper src dest cb) src h 0 len).map (Outcome.map fun _ => Value.object dest) := by
  unfold Objects.ArrayFlat.finish Objects.ArrayFlat.into Objects.ArrayFlat.frame bounded
  by_cases small : len ≤ budget
  · rw [ite_eq_left small,ite_eq_left small]
    apply congrArg
    apply walk_eq
    intro t pos i x
    cases cb with
    | none => exact expand_eq dest t pos i x
    | some f =>
      rw [mapper]
      apply under (first:=callback t ⟨f,.undef,[x,index i,.object src]⟩)
      exact fun y u => expand_eq dest u pos i y
  · rw [ite_eq_right small,ite_eq_right small]

theorem flatten_eq (h : Realm) (src : ObjectId) (cb : Option SpeciesScripts.V) :
    Objects.ArrayFlat.invoke engine budget 1 h ⟨method cb,.object src⟩ =
      flatten h src cb := by
  change Objects.ArrayFlat.start engine budget 1 (method cb) src h = _
  rw [Objects.ArrayFlat.start,flatten]
  apply under (first:=measure h src)
  intro len t
  cases cb with
  | none =>
    apply under (first:=ops.allocate t src 0)
    exact fun d u => finish_eq d src u len none
  | some f =>
    dsimp only [method,Objects.ArrayFlat.configure,engine,ops,Option.any]
    by_cases available : callable t f = true
    · rw [ite_eq_left available]
      simp only [available,Bool.not_true]
      apply under (first:=ops.allocate t src 0)
      exact fun d u => finish_eq d src u len (some f)
    · rw [ite_eq_right available]
      simp only [Bool.eq_false_iff.mpr available,Bool.not_false,↓reduceIte]
      rfl

theorem flatten_iff {h : Realm} {src : ObjectId} {cb : Option V}
    {out : Outcome State V} :
    flatten h src cb = some out ↔
      Objects.ArrayFlat.Executes engine budget 1 h ⟨method cb,.object src⟩ out := by
  rw [← flatten_eq,Objects.ArrayFlat.invoke_iff]

end Legacy
end JsProof.Test262.ArrayFlat
