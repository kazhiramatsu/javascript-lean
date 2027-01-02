import FlowClassRegExpSpeciesPlan

/-! ECMA-262 §22.2.6.9. The new iterator is allocated only after the
    clone's lastIndex assignment succeeds. Capture the observed flags, even
    if the returned matcher has different internal flags. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.MatchAllSchedule
open Objects
open Values (Text Number)
open ObjectEffect (Code next)
open Effect (Implements)
open OrdinaryAccess (Dispatcher Dispatches)
open PatternClone (Methods Models)
open RegExpMatchAll (Matcher offset Ops)
open RegExpExec (lastKey)
open ReplacementSchedule (proceed)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S} {set : Dispatcher S Q R}

def iterator (ops : Ops S) (s flags : Text) (r : Matcher) (k : Nat) :
    Code S Q R RegExpMatchAll.Result := .read fun h =>
  let (j,t) := h.allocate (RegExpMatchAll.generator ops)
  .write t (.done (.normal ⟨j,r,s,flags,k⟩))

theorem iterator_iff (ops : Ops S) (s flags r k) :
    Implements sys (iterator ops s flags r k)
      (fun h => some (RegExpMatchAll.create ops s flags r k h)) := by
  intro h out t
  rw [iterator,Runs.read_iff,Runs.write_iff,Runs.done_iff,Option.some.injEq]
  exact ⟨fun ⟨a,b⟩ => by cases a; cases b; rfl,
    fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩⟩

def store (set : Dispatcher S Q R) (ops : Ops S) (s flags : Text) (r : Matcher) (n : Number) :=
  next (OrdinaryAccess.set set r.id lastKey (.primitive (.number (.ofNat (offset n))))
    (.object r.id) ops.species.fuel) fun yes =>
      if yes then iterator ops s flags r (offset n) else .done .typeError

theorem store_iff (put : Dispatches sys set ops.setter) (s flags r n) :
    Implements sys (store set ops s flags r n) (RegExpMatchAll.store ops s flags r n) := by
  intro h out t
  rw [store,RegExpMatchAll.store]
  refine proceed (OrdinaryAccess.set_iff put ..) ?_
  intro yes
  cases yes with
  | true => exact iterator_iff ..
  | false => exact Implements.done _

def finish (m : Methods S Q R) (set : Dispatcher S Q R) (ops : Ops S) (i : ObjectId)
    (s flags : Text) (r : Matcher) :=
  next (OrdinaryAccess.get m.getter i lastKey (.object i) ops.species.fuel) fun v =>
    next (PatternActions.number m.conversion ops.strings v) (store set ops s flags r)

theorem finish_iff (ok : Models sys m ops) (put : Dispatches sys set ops.setter) (i s flags r) :
    Implements sys (finish m set ops i s flags r) (RegExpMatchAll.finish ops i s flags r) := by
  intro h out t
  rw [finish,RegExpMatchAll.finish]
  refine proceed (OrdinaryAccess.get_iff ok.getter ..) ?_
  intro v
  exact proceed (PatternActions.number_iff (ops := ops.strings) ok.convert v)
    (store_iff put s flags r)

end JsProof.Flow.MatchAllSchedule
