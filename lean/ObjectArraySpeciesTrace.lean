import ObjectArraySpecies

/-! A successful allocation decision records each effectful lookup and
its continuation. A throw from an earlier stage retains exactly its
own heap. Neither lookup is run for a known non-array. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArraySpecies

variable {S : Type} {ops : Ops S} {h : Heap S} {id n : Nat} {out : Outcome S ObjectId}

inductive Then {A : Type} (eval : Option (Outcome S A))
    (next : A → Heap S → Outcome S ObjectId → Prop) : Outcome S ObjectId → Prop where
  | abrupt : eval = some (.typeError,t) → Then eval next (.typeError,t)
  | raised : eval = some (.throwValue x,t) → Then eval next (.throwValue x,t)
  | normal : eval = some (.normal a,t) → next a t result → Then eval next result

theorem then_iff {A : Type} {eval : Option (Outcome S A)}
    {call : A → Heap S → Option (Outcome S ObjectId)}
    {next : A → Heap S → Outcome S ObjectId → Prop}
    (run : ∀ a t, call a t = some out ↔ next a t out) :
    (eval.bind fun result => Outcome.bind result call) = some out ↔ Then eval next out := by
  constructor
  · intro ok
    cases first : eval with
    | none => rw [first] at ok; cases ok
    | some pair =>
      obtain ⟨tag,t⟩ := pair
      rw [first] at ok
      cases tag with
      | typeError => cases ok; exact .abrupt rfl
      | throwValue => cases ok; exact .raised rfl
      | normal a => exact .normal rfl ((run a t).mp ok)
  · intro ok
    cases ok with
    | abrupt first | raised first => rw [first]; rfl
    | normal first done => rw [first]; exact (run _ _).mpr done

def Species (ops : Ops S) (h : Heap S) (ctor n : Nat) (out : Outcome S ObjectId) : Prop :=
  if skip ops h ctor then ops.fresh h n = some out
  else Then (ops.get h ctor speciesKey) (fun v t result => finish ops t n (normalize v) = some result) out

def Through (ops : Ops S) (h : Heap S) (n : Nat) (v : Value) (out : Outcome S ObjectId) : Prop :=
  match v with
  | .object ctor => Species ops h ctor n out
  | x => finish ops h n x = some out

def Creates (ops : Ops S) (h : Heap S) (id n : Nat) (out : Outcome S ObjectId) : Prop :=
  Then (ops.isArray h id)
    (fun yes t result => if yes then
      Then (ops.get t id ctorKey) (fun v u result => Through ops u n v result) result
    else ops.fresh t n = some result) out

theorem through_iff {v : Value} : via ops h n v = some out ↔ Through ops h n v out := by
  cases v with
  | object ctor =>
    rw [via,lookup,Through,Species]
    cases skip ops h ctor with
    | true => exact Iff.rfl
    | false => exact then_iff (fun _ _ => Iff.rfl)
  | _ => exact Iff.rfl

theorem create_iff : create ops h id n = some out ↔ Creates ops h id n out := by
  rw [create,Creates]
  apply then_iff
  intro yes t
  cases yes with
  | false => exact Iff.rfl
  | true => exact then_iff (fun _ _ => through_iff)

theorem Creates.unique {a b : Outcome S ObjectId} (first : Creates ops h id n a)
    (second : Creates ops h id n b) : a = b :=
  Option.some.inj ((create_iff.mpr first).symm.trans (create_iff.mpr second))

end JsProof.Objects.ArraySpecies
