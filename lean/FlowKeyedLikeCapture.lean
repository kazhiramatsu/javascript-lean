import FlowKeyedLikeBuild

/-!
Capture the three fields in order. Prototype accessors must receive
the actual argument object. A mismatching method identity blocks this
profile before iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedLikeComposition
open Objects Flow.Linear KeyedLike
open GeneratorMeta (V key flag num repack unpack guarded)
open KeyedTable (Binding)
open KeyedCombine (Call)
open KeyedConstructorComposition (patch patch_eq fresh fresh_eq)
open KeyedConstruction (ask_store)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedLike.State} {a u : KeyedTable.State} {h : World}
  {i : ObjectId} {v : V} {arg : Instance} {r : Keyed.Record} {table : Keyed.Table}
  {c : Call} {fuel : Nat} {cmd : Cmd} {xs ys : List Cmd} {p : KeyedLike.Program}
  {strict helpers : Bool}


def getterCall (arg : Instance) : Flow.OrdinaryAccess.Dispatcher ObjectBox.State Empty Empty :=
  fun fn self args =>
    if arg.getter = some fn ∧ self = .object arg.self ∧ args = [] then
      .done (.normal (.primitive (.number arg.shape.count)))
    else .done .typeError

theorem dispatches (arg : Instance) :
    Flow.OrdinaryAccess.Dispatches machine (getterCall arg) (getter arg) := by
  intro fn self args h r t
  change Flow.Runs machine (getterCall arg fn self args) h r t ↔
    some (getter arg fn self args h) = some (r,t)
  rw [runs_iff,getterCall,getter];split <;> rfl

def methods (arg : Instance) : KeyedGetRecord.Methods ObjectBox.State :=
  {KeyedRecordComposition.acquire with
    read := fun i k => .read fun h =>
      Flow.OrdinaryAccess.get (getterCall arg) i k (.object i) h.nodes.length}

theorem models (arg : Instance) : KeyedGetRecord.Models (methods arg) (ops arg) :=
  ⟨fun i k h => implementation_eq (Flow.OrdinaryAccess.get_iff (dispatches arg) i k
    (.object i) h.nodes.length) h,KeyedRecordComposition.acquisition.number⟩

def capture (arg : Instance) (a : KeyedTable.State) (i : ObjectId) :
    Query.Op (Keyed.Table × Keyed.Record × World) :=
  match a.table i with
  | some ⟨.set,xs⟩ =>
    (isolate a.heap (KeyedGetRecord.prepare (methods arg) (ops arg) (KeyedTable.slots a)
      (.object i) (.object arg.self))).bind fun
      | (.normal r,h) =>
        insist (decide (r.has = arg.hasFn ∧ r.keys = arg.keysFn)) (.done (xs,r,h))
      | _ => .blocked "record acquisition threw"
  | _ => .blocked "expected a Set receiver"

theorem capture_eq (arg : Instance) (a : KeyedTable.State) (i : ObjectId) :
    Query.eval (capture arg a i) = KeyedLike.lookup arg a i := by
  unfold capture KeyedLike.lookup
  cases a.table i with
  | none => rfl
  | some pair =>
    rcases pair with ⟨kind,xs⟩
    cases kind with
    | set =>
      dsimp only
      rw [Query.bind,Query.run,KeyedGetRecord.prepare_eq (models arg)]
      apply continue_eq;rintro ⟨out,h⟩
      cases out with
      | normal r => dsimp only;rw [Query.test];rfl
      | _ => rfl
    | _ => rfl

theorem captured : Trace (capture arg a i) () (table,r,h) () ↔ Captured arg a i table r h := by
  rw [Trace,Query.trace,capture_eq,KeyedLike.lookup_iff]

theorem reads (ok : Trace (capture arg a i) () (table,r,h) ()) :
    ∃ raw t u w, Get (getter arg) a.heap arg.self Keyed.sizeKey (.object arg.self)
      a.heap.nodes.length (.normal raw,t) ∧
    Keyed.ReadSize (ops arg) a.heap arg.self r.size u ∧
    Get (getter arg) u arg.self Keyed.hasKey (.object arg.self)
      u.nodes.length (.normal (.object arg.hasFn),w) ∧
    Get (getter arg) w arg.self Keyed.keysKey (.object arg.self)
      w.nodes.length (.normal (.object arg.keysFn),h) := (captured.mp ok).gets

end JsProof.Test262.KeyedLikeComposition
