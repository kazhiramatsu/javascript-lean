import ObjectArrayFlatWalk

/-!
Each present entry can be mapped once, expanded as an array, or placed.
A child receives no mapper. Depth zero bypasses IsArray entirely. A
positive infinite depth persists across recursive calls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayFlat
open Values

structure Ops (S : Type) where
  callback : ArrayCallback.Ops S
  isArray : Heap S → ObjectId → Option (Outcome S Bool)

inductive Depth where
  | finite (n : Nat)
  | infinite
  deriving Repr, DecidableEq, Lean.ToExpr

def Depth.ofOffset : ArraySearch.Offset → Depth
  | .natural n => .finite n
  | .posInfinity => .infinite
  | _ => .finite 0

def Depth.inner : Depth → Option Depth
  | .finite 0 => none
  | .finite (n+1) => some (.finite n)
  | .infinite => some .infinite

structure Mapper where
  callback : Value
  thisArg : Value
  deriving Repr, DecidableEq, Lean.ToExpr

def Mapper.args (m : Mapper) (source i : Nat) (x : Value) : ArrayCallback.Invocation :=
  ⟨m.callback,m.thisArg,[x,ArrayCallback.indexValue i,.object source]⟩

abbrev Child (S : Type) := Depth → ObjectId → Heap S → Nat → Nat → Option (Output S)
abbrev ChildRule (S : Type) := Depth → ObjectId → Heap S → Nat → Nat → Output S → Prop

variable {S : Type}

def measure (o : Ops S) (h : Heap S) (src : ObjectId) : Option (Output S) :=
  Outcome.after (o.callback.base.get h src Assign.lengthKey) fun len t =>
    (o.callback.base.convert t len).map (Outcome.map ArraySearch.toLength)

def place (o : Ops S) (target : ObjectId) : Place S := fun h pos _ v =>
  if pos < ArraySearch.limit then
    (o.callback.create h target pos v).map (Outcome.map fun _ => pos+1)
  else some (.typeError,h)

def expand (o : Ops S) (target : ObjectId) (child : Child S) (depth : Depth) : Place S :=
  match depth.inner with
  | none => place o target
  | some d => fun h pos i v =>
    match v with
    | .object item =>
      Outcome.after (o.isArray h item) fun isArray t =>
        if isArray then
          Outcome.after (measure o t item) fun len u => child d item u pos len
        else place o target t pos i v
    | _ => place o target h pos i v

def mapper (o : Ops S) (src : ObjectId) (next : Place S) : Option Mapper → Place S
  | none => next
  | some fn => fun h pos i v =>
    Outcome.after (o.callback.invoke h (fn.args src i v)) fun y t => next t pos i y

def Placed (o : Ops S) (target : ObjectId) : Rule S := fun h pos _ v out =>
  if pos < ArraySearch.limit then
    ∃ r, o.callback.create h target pos v = some r ∧ Outcome.map (fun _ => pos+1) r = out
  else out = (.typeError,h)

def Expanded (o : Ops S) (target : ObjectId) (child : ChildRule S) (depth : Depth) : Rule S :=
  match depth.inner with
  | none => Placed o target
  | some d => fun h pos i v =>
    match v with
    | .object item =>
      Outcome.Then (o.isArray h item) (fun isArray t =>
        if isArray then
          Outcome.Then (measure o t item) (fun len u => child d item u pos len)
        else Placed o target t pos i v)
    | _ => Placed o target h pos i v

def Mapped (o : Ops S) (src : ObjectId) (next : Rule S) : Option Mapper → Rule S
  | none => next
  | some fn => fun h pos i v =>
    Outcome.Then (o.callback.invoke h (fn.args src i v)) (fun y t => next t pos i y)

variable {o : Ops S} {target src pos i : Nat} {h : Heap S} {v : Value} {out : Output S}
  {depth : Depth} {child : Child S} {rule : ChildRule S} {m : Option Mapper}

theorem place_iff : place o target h pos i v = some out ↔ Placed o target h pos i v out := by
  unfold place Placed
  by_cases fits : pos < ArraySearch.limit
  · rw [ite_eq_left fits,ite_eq_left fits]
    exact ⟨Assign.map_some,fun ⟨_,done,eq⟩ => by rw [done,Option.map_some,eq]⟩
  · rw [ite_eq_right fits,ite_eq_right fits]
    exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩

theorem expand_iff
    (recurProof : ∀ {d j t a b r}, child d j t a b = some r ↔ rule d j t a b r) :
    expand o target child depth h pos i v = some out ↔
      Expanded o target rule depth h pos i v out := by
  unfold expand Expanded
  cases depth.inner with
  | none => exact place_iff (i:=i)
  | some d =>
    cases v with
    | object item =>
      apply Outcome.then_iff
      intro yes t
      cases yes with
      | true => exact Outcome.then_iff fun _ _ => recurProof
      | false => exact place_iff (i:=i)
    | _ => exact place_iff (i:=i)

theorem mapper_iff {next : Place S} {rel : Rule S}
    (follow : ∀ {t pos i v r}, next t pos i v = some r ↔ rel t pos i v r) :
    mapper o src next m h pos i v = some out ↔ Mapped o src rel m h pos i v out := by
  cases m with
  | none => exact follow
  | some => exact Outcome.then_iff fun _ _ => follow

end JsProof.Objects.ArrayFlat
