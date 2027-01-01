import FlowClassSearchMethods

/-! Capture the length once, before any coercion of the optional start.
    The saved operations identify the query for the relational semantics.
    Only machine code issues calls, including during the later scan. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.IndexSearch
open Objects
open Objects.ArraySearch (Request Ops Query Method Trail Offset)
open ObjectEffect (Code next)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

def fromIndex (m : Methods S Q R) (ops : Ops S) (r : Request) (i : ObjectId) (length : Nat) :
    Code S Q R (Query S) :=
  match length,r.fromIndex with
  | 0,_ | _,none => .done (.normal (ArraySearch.requestQuery ops r i length none))
  | _+1,some v => Coercion.transform (m.convert v)
      (Outcome.map fun offset => ArraySearch.requestQuery ops r i length (some offset))

theorem fromIndex_iff (ok : Models sys m ops) (r i length) :
    Implements sys (fromIndex m ops r i length) (ArraySearch.afterLength ops r i length) := by
  cases length with
  | zero => exact Implements.done (Objects.Completion.normal _)
  | succ n =>
    intro h a t
    unfold fromIndex ArraySearch.afterLength
    cases r.fromIndex with
    | none => exact Implements.done (Objects.Completion.normal _)
    | some v =>
      exact ObjectEffect.map (ok.convert v)
        (Outcome.map fun offset => ArraySearch.requestQuery ops r i (n+1) (some offset))

def prepare (m : Methods S Q R) (ops : Ops S) (r : Request) : Code S Q R (Query S) :=
  next (boxed m r.receiver) fun i =>
  next (m.get i Assign.lengthKey) fun raw =>
  next (m.convert raw) fun n =>
    fromIndex m ops r i (ArraySearch.toLength n)

theorem prepare_iff (ok : Models sys m ops) (r) :
    Implements sys (prepare m ops r) (fun h => ArraySearch.prepare ops h r) := by
  unfold prepare ArraySearch.prepare
  apply ObjectEffect.chain (boxed_iff ok _)
  intro i
  apply ObjectEffect.chain (ok.get i _)
  intro raw
  apply ObjectEffect.chain (ok.convert raw)
  intro n
  exact fromIndex_iff ok _ _ _

theorem prepared {h t : Heap S} {r : Request} {q : Query S}
    (done : ArraySearch.prepare ops h r = some (.normal q,t)) :
    q.ops = ops ∧ q.method = r.method ∧ q.needle = r.needle := by
  obtain ⟨_,_,_,_,_,_,_,_,_,start⟩ := ArraySearch.measured_iff.mp done
  generalize ArraySearch.toLength _ = n at *
  cases start <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Flow.IndexSearch
