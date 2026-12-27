import ObjectArrayEditPlan

/-! Shared preparation of an array edit. LengthOfArrayLike runs before
either argument conversion. Allocation follows the splice length
overflow check, and may itself throw or change the source. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayEdit

structure Ops (S : Type) where
  base : ArraySearch.Ops S
  allocate : Heap S → ObjectId → Nat → Option (Outcome S ObjectId)
  create : Heap S → ObjectId → Nat → Value → Option (Outcome S Unit)
  put : Heap S → ObjectId → Key → Value → Option (Outcome S Unit)
  erase : Heap S → ObjectId → Key → Option (Outcome S Unit)

variable {S : Type}

def measure (ops : Ops S) (h : Heap S) (i : ObjectId) : Option (Outcome S ArraySearch.Offset) :=
  (ops.base.get h i Assign.lengthKey).bind fun length =>
    Outcome.bind length fun v t => ops.base.convert t v

def remaining (ops : Ops S) (h : Heap S) (r : Request) : Option (Outcome S ArraySearch.Offset) :=
  match r.second with
  | none => some (.normal (.natural 0),h)
  | some x => ops.base.convert h x

def allocate (ops : Ops S) (h : Heap S) (r : Request) (i len : Nat)
    (first second : ArraySearch.Offset) : Option (Outcome S Plan) :=
  let count := r.count len (relative len first) second
  if len-count+r.items.length > ArraySearch.limit then some (.typeError,h)
  else (ops.allocate h i count).map (Outcome.map fun target => r.plan i target len first second)

def prepare (ops : Ops S) (h : Heap S) (r : Request) : Option (Outcome S Plan) :=
  (ArraySearch.toObject ops.base h r.receiver).bind fun boxed =>
    Outcome.bind boxed fun i t =>
      (measure ops t i).bind fun size =>
        Outcome.bind size fun n u =>
          (ops.base.convert u r.start).bind fun first =>
            Outcome.bind first fun x v =>
              (remaining ops v r).bind fun second =>
                Outcome.bind second fun y w => allocate ops w r i (ArraySearch.toLength n) x y

variable {ops : Ops S} {h t u v w : Heap S} {r : Request} {i len : Nat}
  {n x y : ArraySearch.Offset} {e : Value}

theorem measured {size : Value}
    (read : ops.base.get h i Assign.lengthKey = some (.normal size,t)) :
    measure ops h i = ops.base.convert t size := by rw [measure,read]; rfl

theorem length_throws (boxed : ArraySearch.toObject ops.base h r.receiver = some (.normal i,t))
    (raised : ops.base.get t i Assign.lengthKey = some (.throwValue e,u)) :
    prepare ops h r = some (.throwValue e,u) := by
  rw [prepare,boxed]
  dsimp only [Option.bind,Outcome.bind,measure]
  rw [raised]

theorem start_throws (boxed : ArraySearch.toObject ops.base h r.receiver = some (.normal i,t))
    (measured : measure ops t i = some (.normal n,u))
    (raised : ops.base.convert u r.start = some (.throwValue e,v)) :
    prepare ops h r = some (.throwValue e,v) := by
  rw [prepare,boxed]
  dsimp only [Option.bind,Outcome.bind]
  rw [measured]
  dsimp only [Option.bind,Outcome.bind]
  rw [raised]

theorem count_throws (boxed : ArraySearch.toObject ops.base h r.receiver = some (.normal i,t))
    (measured : measure ops t i = some (.normal n,u))
    (first : ops.base.convert u r.start = some (.normal x,v))
    (raised : remaining ops v r = some (.throwValue e,w)) :
    prepare ops h r = some (.throwValue e,w) := by
  rw [prepare,boxed]
  dsimp only [Option.bind,Outcome.bind]
  rw [measured]
  dsimp only [Option.bind,Outcome.bind]
  rw [first]
  dsimp only [Option.bind,Outcome.bind]
  rw [raised]

theorem captured (boxed : ArraySearch.toObject ops.base h r.receiver = some (.normal i,t))
    (measured : measure ops t i = some (.normal n,u))
    (first : ops.base.convert u r.start = some (.normal x,v))
    (second : remaining ops v r = some (.normal y,w)) :
    prepare ops h r = allocate ops w r i (ArraySearch.toLength n) x y := by
  rw [prepare,boxed]
  dsimp only [Option.bind,Outcome.bind]
  rw [measured]
  dsimp only [Option.bind,Outcome.bind]
  rw [first]
  dsimp only [Option.bind,Outcome.bind]
  rw [second]

theorem overflow (large : len-r.count len (relative len x) y+r.items.length > ArraySearch.limit) :
    allocate ops h r i len x y = some (.typeError,h) := by
  unfold allocate
  exact ite_eq_left large

theorem allocated {j : ObjectId}
    (small : len-r.count len (relative len x) y+r.items.length ≤ ArraySearch.limit)
    (made : ops.allocate h i (r.count len (relative len x) y) = some (.normal j,t)) :
    allocate ops h r i len x y = some (.normal (r.plan i j len x y),t) := by
  unfold allocate
  dsimp only
  rw [ite_eq_right (Nat.not_lt.mpr small),made]
  rfl

private theorem normal_next {S A B : Type} {source : Option (Outcome S A)}
    {k : A → Heap S → Option (Outcome S B)} {v : B} {t : Heap S}
    (ok : (source.bind fun x => Outcome.bind x k) = some (.normal v,t)) :
    ∃ a u, source = some (.normal a,u) ∧ k a u = some (.normal v,t) := by
  obtain ⟨⟨result,u⟩,done,tail⟩ := Assign.bind_some_iff.mp ok
  cases result with
  | normal a => exact ⟨a,u,done,tail⟩
  | _ => cases tail

theorem prepared {p : Plan} (done : prepare ops h r = some (.normal p,t)) :
    ∃ i j n x y source afterSize afterFirst afterSecond,
      ArraySearch.toObject ops.base h r.receiver = some (.normal i,source) ∧
      measure ops source i = some (.normal n,afterSize) ∧
      ops.base.convert afterSize r.start = some (.normal x,afterFirst) ∧
      remaining ops afterFirst r = some (.normal y,afterSecond) ∧
      ops.allocate afterSecond i p.count = some (.normal j,t) ∧
      p = r.plan i j (ArraySearch.toLength n) x y ∧ p.finalLength ≤ ArraySearch.limit := by
  unfold prepare at done
  obtain ⟨i,source,box,rest⟩ := normal_next done
  obtain ⟨n,afterSize,size,tail⟩ := normal_next rest
  obtain ⟨x,afterFirst,first,next⟩ := normal_next tail
  obtain ⟨y,afterSecond,second,ready⟩ := normal_next next
  unfold allocate at ready
  dsimp only at ready
  split at ready
  · cases ready
  · next small =>
    obtain ⟨⟨result,final⟩,made,eq⟩ := Assign.map_some ready
    cases result with
    | normal j =>
      cases eq
      exact ⟨i,j,n,x,y,source,afterSize,afterFirst,afterSecond,
        box,size,first,second,made,rfl,Nat.le_of_not_lt small⟩
    | _ => cases eq

end JsProof.Objects.ArrayEdit
