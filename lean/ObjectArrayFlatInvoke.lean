import ObjectArrayFlatProgress

/-!
ECMA-262 (2025) §§23.1.3.13–14. Read length before converting depth or
checking the mapper. Allocation always asks for zero slots. A callback's
return value can be expanded once, with no mapper in child frames.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayFlat
open Values

inductive Method where
  | flat (depth : Value)
  | flatMap (callback thisArg : Value)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Request where
  method : Method
  receiver : Value
  deriving Repr, DecidableEq, Lean.ToExpr

structure Mode where
  depth : Depth
  mapper : Option Mapper
  deriving Repr, DecidableEq, Lean.ToExpr

def Mode.flat (offset : ArraySearch.Offset) : Mode := ⟨Depth.ofOffset offset,none⟩

variable {S : Type}

def configure (o : Ops S) (h : Heap S) : Method → Option (Outcome S Mode)
  | .flat (.primitive .undef) => some (.normal ⟨.finite 1,none⟩,h)
  | .flat v => (o.callback.base.convert h v).map (Outcome.map Mode.flat)
  | .flatMap fn self =>
    if o.callback.callable h fn then
      some (.normal ⟨.finite 1,some ⟨fn,self⟩⟩,h)
    else some (.typeError,h)

def finish (o : Ops S) (width fuel src len : Nat) (mode : Mode) (target : ObjectId)
    (h : Heap S) :=
  (into o target width fuel mode.mapper mode.depth src h 0 len).map
    (Outcome.map fun _ => Value.object target)

def start (o : Ops S) (width fuel : Nat) (method : Method) (src : ObjectId) (h : Heap S) :=
  Outcome.after (measure o h src) fun len t =>
    Outcome.after (configure o t method) fun mode u =>
      Outcome.after (o.callback.allocate u src 0) (finish o width fuel src len mode)

def invoke (o : Ops S) (width fuel : Nat) (h : Heap S) (r : Request) :=
  Outcome.after (ArraySearch.toObject o.callback.base h r.receiver)
    (start o width fuel r.method)

def Finished (o : Ops S) (width fuel src len : Nat) (mode : Mode) (target : ObjectId)
    (h : Heap S) (out : Outcome S Value) :=
  ∃ result, Into o target width fuel mode.mapper mode.depth src h 0 len result ∧
    Outcome.map (fun _ => Value.object target) result = out

def Started (o : Ops S) (width fuel : Nat) (method : Method) (src : ObjectId) (h : Heap S) :=
  Outcome.Then (measure o h src) (fun len t =>
    Outcome.Then (configure o t method) (fun mode u =>
      Outcome.Then (o.callback.allocate u src 0) (Finished o width fuel src len mode)))

def Executes (o : Ops S) (width fuel : Nat) (h : Heap S) (r : Request) :=
  Outcome.Then (ArraySearch.toObject o.callback.base h r.receiver)
    (Started o width fuel r.method)

variable {o : Ops S} {width fuel width' fuel' src len target : Nat} {h t : Heap S}
  {method : Method} {r : Request} {out : Outcome S Value} {mode : Mode}

theorem finish_iff :
    finish o width fuel src len mode target h = some out ↔
      Finished o width fuel src len mode target h out := by
  constructor
  · intro ok
    obtain ⟨result,ran,eq⟩ := Assign.map_some ok
    exact ⟨result,into_iff.mp ran,eq⟩
  · rintro ⟨_,hit,rfl⟩
    rw [finish,into_iff.mpr hit];rfl

theorem start_iff :
    start o width fuel method src h = some out ↔ Started o width fuel method src h out :=
  Outcome.then_iff fun _ _ => Outcome.then_iff fun _ _ => Outcome.then_iff fun _ _ => finish_iff

theorem invoke_iff :
    invoke o width fuel h r = some out ↔ Executes o width fuel h r out :=
  Outcome.then_iff fun _ _ => start_iff

theorem Executes.relax (proof : Executes o width fuel h r out)
    (bound : width ≤ width') (more : fuel ≤ fuel') :
    Executes o width' fuel' h r out := by
  refine then_mono ?_ proof
  intro src t q hit
  refine then_mono ?_ hit
  intro len u result ready
  refine then_mono ?_ ready
  intro mode v answer configured
  refine then_mono ?_ configured
  intro target g final done
  obtain ⟨x,tree,eq⟩ := done
  exact ⟨x,into_mono bound more tree,eq⟩

theorem Executes.deterministic {other : Outcome S Value}
    (a : Executes o width fuel h r out) (b : Executes o width' fuel' h r other) :
    out = other := by
  have left := invoke_iff.mpr (a.relax (Nat.le_add_right width width')
    (Nat.le_add_right fuel fuel'))
  have right := invoke_iff.mpr (b.relax (Nat.le_add_left width' width)
    (Nat.le_add_left fuel' fuel))
  exact Option.some.inj (left.symm.trans right)

theorem mapper_at_depth_one {fn self : Value}
    (ok : configure o h (.flatMap fn self) = some (.normal mode,t)) :
    o.callback.callable h fn = true ∧ mode.mapper = some ⟨fn,self⟩ ∧
      mode.depth = .finite 1 ∧ t = h := by
  rw [configure] at ok
  split at ok
  next yes => cases ok;exact ⟨yes,rfl,rfl,rfl⟩
  next => cases ok

theorem length_first {error : Value}
    (failed : measure o h src = some (.throwValue error,t)) :
    start o width fuel method src h = some (.throwValue error,t) :=
  Outcome.abort failed _

theorem noncallable {fn self : Value}
    (measured : measure o h src = some (.normal len,t))
    (bad : o.callback.callable t fn = false) :
    start o width fuel (.flatMap fn self) src h = some (.typeError,t) := by
  rw [start,Outcome.after,measured]
  dsimp only [Option.bind,Outcome.bind,configure]
  rw [bad];rfl

end JsProof.Objects.ArrayFlat
