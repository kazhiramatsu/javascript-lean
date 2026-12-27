import Test262NumberFormatInput
import ObjectArrayJoin
import Test262Reflexivity

/-!
Pure literal construction is distinct from conversion-time effects.
The counter moves through the same World as Number wrappers. Array
conversion dynamically obtains join and uses the shared length and
index semantics. Only zero or one numeric element is in the grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.NumberFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)

def joinOps : ArrayJoin.Ops State where
  base := {
    box := fun _ _ => none
    get := Compound.conversion.get
    has := fun _ _ _ => none
    convert := fun h v => do
      let .primitive (.number n) := v | none
      return (.normal (ArraySearch.truncate n),h) }
  text h v := do
    let .primitive (.number n) := v | none
    return (.normal (← render (.shortest false) n),h)

def join (h : World) (id : ObjectId) : Option (Outcome State V) := do
  let v ← ObjectBox.read h id (key "join")
  guard (decide (v = .object joinId))
  let (.normal ds,t) ← ArrayJoin.invoke joinOps h (.object id) .undef 1 | none
  return (.normal (.primitive (.text ds)),t)

def increment (h : World) : Option World := do
  let .primitive (.number n) ← ObjectBox.lookup h "calls" | none
  let .normal (.primitive (.number m)) ←
    Compound.compute .add (.primitive (.number n)) (num 1) | none
  return put h "calls" (.primitive (.number m))

def Incremented (h t : World) : Prop :=
  ∃ n m, ObjectBox.lookup h "calls" = some (.primitive (.number n)) ∧
    Compound.compute .add (.primitive (.number n)) (num 1) =
      some (.normal (.primitive (.number m))) ∧ t = put h "calls" (.primitive (.number m))

def hook (h : World) (fn self : V) (args : List V) : Option (Outcome State V) := do
  guard args.isEmpty
  let .object id := self | none
  let .object method := fn | none
  if method = Brand.ordinary.method then return (.normal self,h)
  if method = baseText then return (.normal (str "[object Object]"),h)
  -- Only the NaN conversion of fresh function expressions is observable.
  if method = functionText then return (.normal (str "function() {}"),h)
  if method = arrayText then return ← join h id
  if method = failId then return (.throwValue (.object testError),h)
  if method = countId then return (.normal (.primitive (.number .posInfinity)),← increment h)
  Compound.valueOf h fn self args

def operations : Conversion.Operations State :=
  {Compound.conversion with
    callable := fun _ v => match v with
      | .object f => decide (16 ≤ f ∧ f < testError)
      | _ => false
    call := hook}

def toPrimitive (h : World) (v : V) :=
  Conversion.Exotic.run operations 11 h (some .number) v

variable {h t : World} {id : ObjectId} {v : V} {out : Outcome State V}

theorem join_effect (ok : join h id = some out) :
    ClassBoxed.Data h id (key "join") (.object joinId) ∧
    ∃ ds t work, ArrayJoin.Executes joinOps h (.object id) .undef (.normal ds,t) work ∧
      work ≤ 1 ∧ out = (.normal (.primitive (.text ds)),t) := by
  obtain ⟨_,found,ok⟩ := unpack ok
  obtain ⟨_,same,ok⟩ := unpack ok
  rw [of_decide_eq_true (guarded same)] at found
  obtain ⟨⟨status,_⟩,ran,done⟩ := unpack ok
  cases status <;> cases done
  obtain ⟨_,executed,small⟩ := ArrayJoin.invoke_iff.mp ran
  exact ⟨ClassBoxed.data_iff.mp found,_,_,_,executed,small,rfl⟩

theorem increment_iff : increment h = some t ↔ Incremented h t := by
  constructor
  · intro ok
    obtain ⟨v,seen,ok⟩ := unpack ok
    cases v with
    | primitive d =>
      cases d <;> try cases ok
      obtain ⟨result,computed,ok⟩ := unpack ok
      cases result with
      | normal v =>
        cases v with
        | primitive d =>
          cases d <;> cases ok
          exact ⟨_,_,seen,computed,rfl⟩
        | _ => cases ok
      | _ => cases ok
    | _ => cases ok
  · rintro ⟨_,_,seen,computed,rfl⟩
    exact repack seen (repack computed rfl)

theorem zero_add_one :
    Compound.compute .add (num 0) (num 1) = some (.normal (num 1)) := by kernel_rfl

theorem one_call (h : World) :
    increment (put h "calls" (num 0)) =
      some (put (put h "calls" (num 0)) "calls" (num 1)) :=
  repack (x := num 0) rfl (repack zero_add_one rfl)

theorem incremented {id : ObjectId}
    (ok : hook h (.object countId) (.object id) [] = some out) :
    ∃ t, Incremented h t ∧ out = (.normal (.primitive (.number .posInfinity)),t) := by
  change (do
    let z ← increment h
    return (Objects.Completion.normal (Value.primitive (Datum.number .posInfinity)),z)) =
      some out at ok
  obtain ⟨_,updated,done⟩ := unpack ok
  cases done
  exact ⟨_,increment_iff.mp updated,rfl⟩

theorem converts_iff : toPrimitive h v = some out ↔
    Conversion.Exotic.Converts operations 11 h (some .number) v out :=
  Conversion.Exotic.run_iff

theorem count_exact (h : World) :
    let base := put h "calls" (num 0)
    let (id,ready) := base.allocate Form.count.descriptor
    hook ready (.object countId) (.object id) [] =
      some (.normal (.primitive (.number .posInfinity)), put ready "calls" (num 1)) := by
  dsimp only
  let base := put h "calls" (num 0)
  let ready := (base.allocate Form.count.descriptor).2
  have updated : increment ready = some (put ready "calls" (num 1)) :=
    repack (x := num 0) rfl (repack zero_add_one rfl)
  change (do
    let z ← increment ready
    return (Objects.Completion.normal (Value.primitive (Datum.number .posInfinity)),z)) = _
  exact repack updated rfl
end JsProof.Test262.NumberFormat
