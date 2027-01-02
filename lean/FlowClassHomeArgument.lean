import FlowClassHomeMethods

/-! Validate direct receiver shapes before method lookup. A primitive retains its actual value even though lookup starts at its temporary wrapper. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMethod.HomeFlow
open Objects
open StringHome
open Values (Datum Text)
open PrimitiveHome (key)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms isolate)
open BoxedMethod.MethodFlow (fire dispatches)
open BoxedBrand (Slots)
variable {h t : StringHome.World} {i j f : Nat} {r : Ref} {s : Text}

def subject (r : Ref) : Use → StringHome.World
  | .direct _ _ s => world (wrapper s) (some s)
  | .apply x => x.heap
  | .op mode _ x => x.heap r mode

theorem linked_subject (r x) : Linked (subject r x) r := by
  cases x with
  | direct m boxed s => exact linked (wrapper s) (some s) r
  | apply a => exact linked a.node a.data r
  | op op s arg =>
    cases arg with
    | real units => exact linked (wrapper units) (some units) r
    | copied => exact linked (replacement op r) none r

def direct (m : Member) (boxed : Bool) (s : Text) : Code Output :=
  if (BoxedBrand.Receiver.string s).valid then
    let localRef : Ref := ⟨.current,m⟩
    (lookup receiver m.name (actual boxed s) localRef.id 3).bind fun _ =>
      extract localRef (actual boxed s)
  else .blocked "invalid direct string receiver"

theorem direct_iff {m boxed out} :
    Runs machine (direct m boxed s) (subject r (.direct m boxed s)) out t ↔
    Executes r (.direct m boxed s) (out,t) := by
  constructor
  · intro done
    rw [direct] at done
    split at done
    next valid =>
      obtain ⟨_,_,first,second⟩ := Runs.bind_iff.mp done
      obtain ⟨seen,rfl⟩ := data_read.mp first
      rw [Flow.Linear.runs_iff,extract_effect] at second
      rw [←Option.some.inj second]
      exact .direct valid (observes seen _)
    next => cases done
  intro hit
  have done := (executed_iff (i := 0)).mpr hit
  dsimp only [Use.run] at done
  obtain ⟨_,auth,last⟩ := Assign.bind_some_iff.mp done
  unfold guard at auth
  split at auth
  next ok =>
    obtain ⟨valid,seen⟩ := Bool.and_eq_true_iff.mp ok
    rw [direct,ite_eq_left valid]
    refine Runs.bind_iff.mpr ⟨(),_,data_read.mpr ⟨seen,rfl⟩,?_⟩
    rw [Flow.Linear.runs_iff,extract_effect]
    exact last
  next => cases auth

def borrow (r : Ref) (i : SymbolId) (x : Argument) : Code Output :=
  if x.valid then extract r (x.thisArg i) else .blocked "invalid borrowed receiver"

theorem borrow_effect (r i x) : effect (borrow r i x) x.heap = Use.run r i (.apply x) := by
  rw [borrow,Use.run]
  cases x.valid with
  | true => exact extract_effect ..
  | false => rfl

end JsProof.Test262.StringMethod.HomeFlow
