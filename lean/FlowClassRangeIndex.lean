import FlowClassRangeMethods

/-! Index resolution distinguishes a harmless miss from a RangeError.
    The latter allocates its error on the current heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.RangeSchedule
open Objects
open Objects.ArrayRange (Action Request Ops Offset)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

def atPosition (m : Methods S Q R) (i n : Nat) (x : Offset) : Code S Q R Schedule :=
  match ArrayRange.index n x with
  | none => .done (.normal (.done .undef))
  | some j => Coercion.transform (m.edit.base.get i (Assign.indexKey j))
      (Outcome.map ArrayRange.Plan.done)

theorem atPosition_iff (ok : Models sys m ops) (i n x) :
    Implements sys (atPosition m i n x) (fun h => ArrayRange.atPosition ops h i n x) := by
  intro h a t
  dsimp only [atPosition,ArrayRange.atPosition]
  cases ArrayRange.index n x with
  | none => exact Implements.done (Objects.Completion.normal (ArrayRange.Plan.done .undef))
  | some j =>
    exact ObjectEffect.map (ok.edit.base.get i (Assign.indexKey j)) (Outcome.map ArrayRange.Plan.done)

def replace (m : Methods S Q R) (i n : Nat) (x : Offset) (v : Objects.Value) : Code S Q R Schedule :=
  match ArrayRange.index n x with
  | none => m.overflow.bind fun e => .done (.throwValue e)
  | some k => Coercion.transform (m.fresh n)
      (Outcome.map fun target => ArrayRange.Plan.replaced i target n k v)

theorem replace_iff (ok : Models sys m ops) (i n x v) :
    Implements sys (replace m i n x v) (fun h => ArrayRange.replace ops h i n x v) := by
  intro h a t
  dsimp only [replace,ArrayRange.replace]
  cases ArrayRange.index n x with
  | none =>
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨e,u,ran,done⟩
      cases done
      exact congrArg (fun p => some (Objects.Completion.throwValue (A := Schedule) p.1,p.2))
        (Option.some.inj (ok.overflow.mp ran))
    · intro eq
      cases eq
      exact ⟨_,_,ok.overflow.mpr rfl,.done⟩
  | some k =>
    exact ObjectEffect.map (ok.fresh n)
      (Outcome.map fun target => ArrayRange.Plan.replaced i target n k v)

def spliceTarget (m : Methods S Q R) (r : ArrayEdit.Request) (i n : Nat)
    (x y : Offset) : Code S Q R Schedule :=
  let size := n - r.count n (ArrayEdit.relative n x) y + r.items.length
  if size > ArraySearch.limit then .done .typeError
  else Coercion.transform (m.fresh size)
    (Outcome.map fun target => ArrayRange.Plan.spliced (r.plan i target n x y))

theorem spliceTarget_iff (ok : Models sys m ops) (r i n x y) :
    Implements sys (spliceTarget m r i n x y)
      (fun h => ArrayRange.spliceTarget ops h r i n x y) := by
  intro h a t
  dsimp only [spliceTarget,ArrayRange.spliceTarget]
  by_cases full : n - r.count n (ArrayEdit.relative n x) y + r.items.length > ArraySearch.limit
  · rw [ite_eq_left full,ite_eq_left full]
    exact Implements.done (Objects.Completion.typeError (A := Schedule))
  rw [ite_eq_right full,ite_eq_right full]
  exact ObjectEffect.map (ok.fresh _)
    (Outcome.map fun target => ArrayRange.Plan.spliced (r.plan i target n x y))

def splice (m : Methods S Q R) (i n : Nat) (r : ArrayEdit.Request) : Code S Q R Schedule :=
  next (m.edit.base.convert r.start) fun x =>
  next (EditSchedule.second m.edit r) fun y => spliceTarget m r i n x y

theorem splice_iff (ok : Models sys m ops) (i n r) :
    Implements sys (splice m i n r) (fun h => ArrayRange.splice ops h i n r) :=
  chain (ok.edit.base.convert r.start) fun x =>
  chain (EditSchedule.second_iff ok.edit r) fun y => spliceTarget_iff ok r i n x y

end JsProof.Flow.RangeSchedule
