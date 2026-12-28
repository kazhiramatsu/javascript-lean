import ObjectRegExpSplit
import ObjectPostTestPiece

/-! Isolate the nonempty-subject RegExp split loop with its real
dynamic matcher, sticky flags, species result and limit conversion.
A zero limit is already an exit at the very first checkpoint. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSplit.Entry
open Values (Text)
open PostTest.Piece (Frame finish)
open RegExpMatchAll (Matcher)
open RegExpMatches (allocate)
variable {S : Type} {ops : Ops S}

structure Input (S : Type) where
  matcher : Matcher
  q : Request
  fuel : Nat
  heap : Heap S

abbrev Check (S : Type) := Frame (State S) (Completion Value)

def initial (b : Input S) : Check S :=
  ⟨first b.heap,b.fuel,if b.q.limit = 0 then some (.normal (.object b.q.array)) else none⟩

def conclude (ops : Ops S) (b : Input S) (c : Check S) : Option (Outcome S Value) := do
  let (answer,x) ← finish (step (ops.exec b.matcher) b.q) c
  return (answer,x.2)

theorem begin_nonempty {b : Input S} (has : b.q.subject ≠ []) (ops : Ops S) :
    start (ops.exec b.matcher) b.q b.fuel b.heap = conclude ops b (initial b) := by
  rw [start,initial]
  rw [ite_eq_right has]
  split <;> rfl

def prelude (ops : Ops S) (m : Matcher) (s f : Text) (lim : Value) (h : Heap S) :
    Option (Input S) := do
  if s = [] then none else
    let t := allocate ops.prototype h
    if lim = .undef then
      return ⟨m,request ops s f m t.1 Arrays.maxLength,ops.iterations s,t.2⟩
    else
      let (.normal n,u) ← Strings.toNumber ops.realm.strings t.2 lim | none
      return ⟨m,request ops s f m t.1 (uint n),ops.iterations s,u⟩

theorem collected (ok : prelude ops m s f lim h = some b) :
    collect ops s f lim m h = conclude ops b (initial b) := by
  change restrict ops s f m (allocate ops.prototype h).1 lim (allocate ops.prototype h).2 = _
  unfold prelude at ok
  split at ok
  next => cases ok
  next nonempty =>
    split at ok
    next yes =>
      cases ok
      rw [restrict,ite_eq_left yes]
      rw [← begin_nonempty (by exact nonempty)]
    next no =>
      obtain ⟨_,value,tail⟩ := Assign.bind_some_iff.mp ok
      split at tail
      next =>
        cases tail
        rw [restrict,ite_eq_right no,Outcome.after,value]
        rw [← begin_nonempty (by exact nonempty)]
        rfl
      next => cases tail

def launch (ops : Ops S) (h : Heap S) (i : ObjectId) (arg lim : Value) :
    Option (Input S) := do
  let r := ops.realm
  let (.normal s,t) ← Strings.toText r.strings h arg | none
  let (.normal c,u) ← SpeciesConstructor.run r.species t i | none
  let (.normal v,w) ← RegExpFlags.access r.species.getter r.flagsGetter r.species.fuel u i
    Strings.Protocol.flags | none
  let (.normal f,y) ← Strings.toText r.strings w v | none
  let (.normal m,z) ← r.construct y c i (sticky f) | none
  prelude ops m s f lim z

theorem started (ok : launch ops h i arg lim = some b) :
    run ops h (.object i) arg lim = conclude ops b (initial b) := by
  obtain ⟨_,value,afterVal⟩ := Assign.bind_some_iff.mp ok
  split at afterVal
  rotate_left
  · cases afterVal
  obtain ⟨_,chosen,afterCtor⟩ := Assign.bind_some_iff.mp afterVal
  split at afterCtor
  rotate_left
  · cases afterCtor
  obtain ⟨_,access,afterGet⟩ := Assign.bind_some_iff.mp afterCtor
  split at afterGet
  rotate_left
  · cases afterGet
  obtain ⟨_,flags,afterFlags⟩ := Assign.bind_some_iff.mp afterGet
  split at afterFlags
  rotate_left
  · cases afterFlags
  obtain ⟨_,constructed,last⟩ := Assign.bind_some_iff.mp afterFlags
  split at last
  next =>
    rw [run,enter,Outcome.after,value]
    dsimp only [Option.bind,Outcome.bind]
    rw [Outcome.after,chosen]
    dsimp only [Option.bind,Outcome.bind]
    rw [build,Outcome.after,access]
    dsimp only [Option.bind,Outcome.bind]
    rw [Outcome.after,flags]
    dsimp only [Option.bind,Outcome.bind]
    rw [Outcome.after,constructed]
    exact collected last
  next => cases last

end JsProof.Objects.RegExpSplit.Entry
