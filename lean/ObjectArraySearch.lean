import ObjectArraySearchMatch

/-! Order of effects in generic array search. Argument expressions have
already been evaluated. ToObject precedes LengthOfArrayLike. The optional
fromIndex is converted only for a nonempty range, and the captured length
survives subsequent mutations. None is an unsupported operation or a
short search budget. It never serves as the result of a failed lookup. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArraySearch

structure Request where
  method : Method
  receiver : Value
  needle : Value := .undef
  fromIndex : Option Value := none
  deriving Repr, DecidableEq, Lean.ToExpr

variable {S : Type}

def toObject (ops : Ops S) (h : Heap S) : Value → Option (Outcome S ObjectId)
  | .primitive .null | .primitive .undef => some (.typeError,h)
  | .object i => some (.normal i,h)
  | v => ops.box h v

def requestQuery (ops : Ops S) (r : Request) (i : ObjectId)
    (len : Nat) (start : Option Offset) : Query S :=
  ⟨ops,r.method,i,r.needle,window r.method len start⟩

def afterLength (ops : Ops S) (r : Request) (i : ObjectId)
    (len : Nat) (h : Heap S) : Option (Outcome S (Query S)) :=
  match len,r.fromIndex with
  | 0,_ | _,none => some (.normal (requestQuery ops r i len none),h)
  | _+1,some val => (ops.convert h val).map
      (Outcome.map fun offset => requestQuery ops r i len (some offset))

def prepare (ops : Ops S) (h : Heap S) (r : Request) : Option (Outcome S (Query S)) :=
  (toObject ops h r.receiver).bind fun boxed =>
    Outcome.bind boxed fun i ready =>
      (ops.get ready i Assign.lengthKey).bind fun size =>
        Outcome.bind size fun value next =>
          (ops.convert next value).bind fun length =>
            Outcome.bind length fun n t => afterLength ops r i (toLength n) t

def run (ops : Ops S) (h : Heap S) (r : Request) (fuel : Nat) : Option (Trail S) :=
  (prepare ops h r).bind fun (out,next) =>
    match out with
    | .typeError => some ⟨.typeError,next,[]⟩
    | .throwValue v => some ⟨.throwValue v,next,[]⟩
    | .normal q => q.scan next 0 fuel

def invoke (ops : Ops S) (h : Heap S) (r : Request) (fuel : Nat) :
    Option (Outcome S Value) :=
  (run ops h r fuel).map (fun t => (t.result.map (answer r.method),t.heap))

inductive Searches (ops : Ops S) (h : Heap S) (r : Request) : Trail S → Prop where
  | typeError : prepare ops h r = some (.typeError,t) → Searches ops h r ⟨.typeError,t,[]⟩
  | thrown : prepare ops h r = some (.throwValue e,t) → Searches ops h r ⟨.throwValue e,t,[]⟩
  | ready : prepare ops h r = some (.normal q,t) → Visits q t 0 out → Searches ops h r out

variable {ops : Ops S} {h u v t : Heap S} {r : Request} {out other : Trail S}
  {fuel i : Nat} {error raw : Value} {len : Offset}

theorem run_iff : run ops h r fuel = some out ↔ Searches ops h r out ∧ out.keys.length ≤ fuel := by
  constructor
  · intro hit
    obtain ⟨⟨result,next⟩,prep,search⟩ := Assign.bind_some_iff.mp hit
    cases result with
    | typeError => cases search; exact ⟨.typeError prep,Nat.zero_le _⟩
    | throwValue => cases search; exact ⟨.thrown prep,Nat.zero_le _⟩
    | normal q =>
      obtain ⟨steps,room⟩ := scan_iff.mp search
      exact ⟨.ready prep steps,room⟩
  · rintro ⟨steps,room⟩
    cases steps with
    | ready prep visits => rw [run,prep]; exact visits.run room
    | typeError prep | thrown prep => rw [run,prep]; rfl

theorem Searches.deterministic (a : Searches ops h r out) (b : Searches ops h r other) :
    out = other :=
  Option.some.inj ((run_iff.mpr ⟨a,Nat.le_add_right _ other.keys.length⟩).symm.trans
    (run_iff.mpr ⟨b,Nat.le_add_left _ out.keys.length⟩))

theorem invoke_iff {result : Outcome S Value} :
    invoke ops h r fuel = some result ↔
    ∃ tr, Searches ops h r tr ∧ tr.keys.length ≤ fuel ∧
      (tr.result.map (answer r.method),tr.heap) = result := by
  constructor
  · intro reached
    obtain ⟨tr,search,eq⟩ := Assign.map_some reached
    obtain ⟨steps,room⟩ := run_iff.mp search
    exact ⟨tr,steps,room,eq⟩
  · rintro ⟨tr,steps,room,rfl⟩
    rw [invoke,run_iff.mpr ⟨steps,room⟩]
    rfl

theorem nullish (bad : r.receiver = .primitive .null ∨ r.receiver = .primitive .undef) :
    run ops h r fuel = some ⟨.typeError,h,[]⟩ := by
  rcases bad with h1|h1 <;> rw [run,prepare,h1] <;> rfl

theorem length_throws (boxed : toObject ops h r.receiver = some (.normal i,u))
    (failed : ops.get u i Assign.lengthKey = some (.throwValue error,t)) :
    run ops h r fuel = some ⟨.throwValue error,t,[]⟩ := by
  rw [run,prepare,boxed]
  dsimp only [Option.bind,Outcome.bind]
  rw [failed]

theorem captured (boxed : toObject ops h r.receiver = some (.normal i,u))
    (readSize : ops.get u i Assign.lengthKey = some (.normal raw,v))
    (measured : ops.convert v raw = some (.normal len,t)) :
    prepare ops h r = afterLength ops r i (toLength len) t := by
  rw [prepare,boxed]
  dsimp only [Option.bind,Outcome.bind]
  rw [readSize]
  dsimp only [Option.bind,Outcome.bind]
  rw [measured]

theorem empty (boxed : toObject ops h r.receiver = some (.normal i,u))
    (readSize : ops.get u i Assign.lengthKey = some (.normal raw,v))
    (measured : ops.convert v raw = some (.normal len,t))
    (zero : toLength len = 0) : run ops h r fuel = some ⟨.normal none,t,[]⟩ := by
  have ok := captured boxed readSize measured
  rw [zero] at ok
  apply run_iff.mpr
  refine ⟨.ready (q := requestQuery ops r i 0 none) ok (.done ?_),Nat.zero_le _⟩
  unfold Window.count
  rw [requestQuery]
  dsimp only
  rw [window_length,Nat.zero_sub]
  exact Nat.lt_irrefl _

theorem offset_throws {arg : Value} {final : Heap S}
    (boxed : toObject ops h r.receiver = some (.normal i,u))
    (readSize : ops.get u i Assign.lengthKey = some (.normal raw,v))
    (measured : ops.convert v raw = some (.normal len,t))
    (live : toLength len ≠ 0) (offset : r.fromIndex = some arg)
    (failed : ops.convert t arg = some (.throwValue error,final)) :
    run ops h r fuel = some ⟨.throwValue error,final,[]⟩ := by
  rw [run,captured boxed readSize measured]
  cases n : toLength len with
  | zero => exact (live n).elim
  | succ =>
    unfold afterLength
    rw [offset]
    dsimp only
    rw [failed]
    rfl

theorem offset_effect {arg : Value} {final : Heap S} {start : Offset}
    (boxed : toObject ops h r.receiver = some (.normal i,u))
    (readSize : ops.get u i Assign.lengthKey = some (.normal raw,v))
    (measured : ops.convert v raw = some (.normal len,t))
    (live : toLength len ≠ 0) (offset : r.fromIndex = some arg)
    (converted : ops.convert t arg = some (.normal start,final)) :
    run ops h r fuel =
      (requestQuery ops r i (toLength len) (some start)).scan final 0 fuel := by
  rw [run,captured boxed readSize measured]
  cases n : toLength len with
  | zero => exact (live n).elim
  | succ =>
    unfold afterLength
    rw [offset]
    dsimp only
    rw [converted]
    rfl

end JsProof.Objects.ArraySearch
