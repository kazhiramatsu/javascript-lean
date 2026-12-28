import Test262IteratorTraceCalls

/-!
The selected method is looked up on the actual receiver before the
argument and any callback object are evaluated. Completion of an eager
operation retains its result and effects. A lazy invocation allocates
an unstarted helper even when its first demand will throw.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorTrace
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Phase Request Op Cursor)

open IteratorPlan (Binding)
open Iteration (Record)

open Iteration.Guard (Need Limit Prepared Entered)

def required : Method → Need
  | .drop | .take => .limit
  | .toArray => .none
  | _ => .function

def argument (h : Memory) : Argument → V × Memory
  | .empty => (.undef,h)
  | .limit n => (.primitive (.number (.ofNat n)),h)
  | .callback code _ =>
    let (id,t) := insert h (.callback code)
    (.object id,t)

def seed : Argument → Option V
  | .callback _ (some d) => some (.primitive d)
  | _ => none

def expose : Outcome Cell Iteration.Eager.Result → Response
  | (.normal (.value v),h) => (.normal v,h)
  | (.normal (.items xs),h) => array h (xs.map some)
  | (.typeError,h) => (.typeError,h)
  | (.throwValue e,h) => (.throwValue e,h)

def eager (h : Memory) (r : Record) (op : Iteration.Eager.Op) : Option Response :=
  (Iteration.Eager.drive (hooks call) r h ⟨op,0⟩ 24).map expose

theorem eager_iff {h r op out} :
    eager h r op = some out ↔
    ∃ n z, n ≤ 24 ∧ Iteration.Eager.Reaches (hooks call) r h ⟨op,0⟩ n z ∧ out = expose z := by
  constructor
  · intro ok
    unfold eager at ok
    cases got : Iteration.Eager.drive (hooks call) r h ⟨op,0⟩ 24 with
    | none => rw [got] at ok; cases ok
    | some z =>
      rw [got] at ok
      cases ok
      obtain ⟨n,le,trace⟩ := Iteration.Eager.drive_iff.mp got
      exact ⟨n,z,le,trace,rfl⟩
  · rintro ⟨_,_,le,trace,rfl⟩
    rw [eager,trace.run le]
    rfl

def start (h : Memory) (r : Record) (init : Option V) :
    Method → V → Option Limit → Option Response
  | .drop,_,some k => some (createHelper h r (.drop k))
  | .take,_,some k => some (createHelper h r (.take k))
  | .map,.object fn,none => some (createHelper h r (.map fn))
  | .flatMap,.object fn,none => some (createHelper h r (.flatMap fn))
  | .filter,.object fn,none => some (createHelper h r (.filter fn))
  | .every,.object fn,none => eager h r (.every fn)
  | .some,.object fn,none => eager h r (.someTrue fn)
  | .find,.object fn,none => eager h r (.find fn)
  | .forEach,.object fn,none => eager h r (.forEach fn)
  | .reduce,.object fn,none => eager h r (.reduce fn init)
  | .toArray,_,none => eager h r (.collect [])
  | _,_,_ => none

def after (m : Method) (arg : V) (init : Option V) : Prepared Cell → Option Response
  | (.normal (k,r),h) => start h r init m arg k
  | (.typeError,h) => some (.typeError,h)
  | (.throwValue e,h) => some (.throwValue e,h)

def invoke (h : Memory) (id : ObjectId) (m : Method) (arg : Argument) : Option Response := do
  guard (decide (staticRead h id (key m.label) = some (.object m.id)))
  let (v,t) := argument h arg
  let ready ← Iteration.Guard.enter context .fixed (required m) t v (.object id)
  after m v (seed arg) ready

def Invoked (h : Memory) (id : ObjectId) (m : Method) (arg : Argument) (out : Response) :=
  Get call h id (key m.label) (.object id) h.nodes.length (.normal (.object m.id),h) ∧
  ∃ v t ready, argument h arg = (v,t) ∧
    Entered context .fixed (required m) t v (.object id) ready ∧
    after m v (seed arg) ready = some out

theorem invoked {h id m arg out} (ok : invoke h id m arg = some out) :
    Invoked h id m arg out := by
  obtain ⟨_,valid,rest⟩ := unpack ok
  obtain ⟨ready,ran,done⟩ := unpack rest
  exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded valid)) call,
    (argument h arg).1,(argument h arg).2,ready,rfl,Iteration.Guard.enter_iff.mp ran,done⟩

def property : Request → Key
  | .next => nextKey
  | .leave => returnKey

def applyMethod (id : ObjectId) : Response → Response
  | (.normal (.object fn),t) =>
    if (hooks call).callable t fn then call fn (.object id) [] t else (.typeError,t)
  | (.throwValue e,t) => (.throwValue e,t)
  | (_,t) => (.typeError,t)

def request (h : Memory) (id : ObjectId) (q : Request) : Option Response := do
  let read ← get call h id (property q) (.object id) h.nodes.length
  return applyMethod id read

theorem request_iff {h id q out} :
    request h id q = some out ↔
    ∃ read, Get call h id (property q) (.object id) h.nodes.length read ∧ out = applyMethod id read := by
  constructor
  · intro ok
    obtain ⟨read,got,eq⟩ := unpack ok
    cases eq
    exact ⟨read,get_iff.mpr got,rfl⟩
  · rintro ⟨_,read,rfl⟩
    exact repack (get_iff.mp read) rfl
end JsProof.Test262.IteratorTrace
