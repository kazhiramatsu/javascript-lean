import Test262IteratorProposalDriver

/-! Array.from takes the iterator path. The helper itself is the
iterator. The successful trace requests precisely one end marker and
never calls the generator's return method. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalSequence
open Objects
open GeneratorMeta (key V guarded)
open IteratorTrace (arrayProto nextFn returnFn)
open IteratorSurface (globalId)
open IteratorStream (identityFn)
open IteratorPlan (staticRead static_get)
open IteratorProposal (Method)

def Frame.input (f : Frame) : Iteration.ArrayFrom.Context :=
  {constructor := .object arrayCtor,items := .object f.helper,symbol := Symbols.Constant.iterator.id}

def Frame.ops (f : Frame) : Iteration.ArrayFrom.Ops (Iteration.Helper.Cell State) where
  hooks := {
    callable _ id := id == identityFn || id == nextFn || id == returnFn
    call id self args h :=
      if self = .object f.helper ∧ args = [] then
        if id = identityFn then (.normal self,h)
        else if id = nextFn then send f h .next
        else if id = returnFn then send f h .leave
        else invalid h
      else invalid h
  }
  length _ _ := none
  construct h ctor size :=
    if ctor = .object arrayCtor then Iteration.ArrayFrom.arrayTarget arrayProto h size else none
  define := Iteration.ArrayFrom.arrayDefine
  finish := Iteration.ArrayFrom.arrayLength

def finished (ns : List Nat) (h : Memory) : Bool :=
  match h.extra.phase with
  | .completed =>
    let s := data h
    decide (s.invalid = false) && s.ended && decide (s.requests = ns.length + 1) && decide (s.returns = 0)
  | _ => false

def Finished (ns : List Nat) (h : Memory) :=
  h.extra.phase = .completed ∧
  (data h).invalid = false ∧ (data h).ended = true ∧
  (data h).requests = ns.length + 1 ∧ (data h).returns = 0

theorem finished_ok {ns h} (ok : finished ns h = true) : Finished ns h := by
  unfold finished at ok
  cases stage : h.extra.phase <;> rw [stage] at ok
  all_goals try cases ok
  obtain ⟨left,noReturn⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨left,count⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨valid,done⟩ := Bool.and_eq_true_iff.mp left
  exact ⟨stage,of_decide_eq_true valid,done,of_decide_eq_true count,of_decide_eq_true noReturn⟩

def collect (h : Memory) (ns : List Nat) (m : Method) (size opt : V) :
    Option (ObjectId × Memory) := do
  guard (decide (staticRead h globalId (key "Array") = some (.object arrayCtor)))
  guard (decide (staticRead h arrayCtor (key "from") = some (.object fromFn)))
  let (f,t) ← launch h ns m size opt
  let ⟨.complete,.normal (.object arr),u⟩ ← Iteration.ArrayFrom.run f.input f.ops 150 t .start | none
  guard (finished ns u)
  return (arr,u)

def Collected (h : Memory) (ns : List Nat) (m : Method) (size opt : V) (arr : ObjectId) (u : Memory) :=
  Read h globalId (key "Array") (.object arrayCtor) ∧
  Read h arrayCtor (key "from") (.object fromFn) ∧
  ∃ f t, Launched h ns m size opt f t ∧
    Iteration.ArrayFrom.Runs f.input f.ops t .start ⟨.complete,.normal (.object arr),u⟩ ∧
    Finished ns u

theorem collected {h ns m size opt arr u} (ok : collect h ns m size opt = some (arr,u)) :
    Collected h ns m size opt arr u := by
  unfold collect at ok
  obtain ⟨_,read,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,meth,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨f,t⟩,opened,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨p,ans,g⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
  cases p <;> try cases ok
  cases ans with
  | normal v =>
    cases v with
    | object id =>
      obtain ⟨_,done,ok⟩ := Assign.bind_some_iff.mp ok
      cases ok
      exact ⟨static_get (of_decide_eq_true (guarded read)),static_get (of_decide_eq_true (guarded meth)),
        f,t,launched opened,Iteration.ArrayFrom.sound ran,finished_ok (guarded done)⟩
    | _ => cases ok
  | _ => cases ok

end JsProof.Test262.IteratorProposalSequence
