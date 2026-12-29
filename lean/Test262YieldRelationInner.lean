import Test262YieldRelationRealm

/-!
GetMethod on a primitive Boolean and the call with no arguments
produce an inner generator. After this acquisition, the shared
delegation protocol performs next, done and value operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldRelation
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorControl (Flow Receipt)
open GeneratorPause (Stage)
open BoxedBrand (World)
open GeneratorMethod (Reply)
open GeneratorMeta (ascii)

def answer (h : World) (v : V) (done : Bool) :=
  h.allocate (Reply.object ⟨v,done⟩)

def issue (v : V) (h : World) : V × World :=
  let (i,t) := answer h v false
  (.object i,t)

inductive InnerOp where
  | valueOf (receiver : V)
  | emit (v : V)

def innerHost (h : World) : InnerOp → Option (V × World)
  | .valueOf v => unbox h v
  | .emit v => some (issue v h)

def innerBody (receiver : V) : Flow InnerOp :=
  .perform (.valueOf receiver) fun b =>
    .perform (.emit b) fun obj => .yieldValue obj

structure Inner where
  id : ObjectId
  cursor : GeneratorPause.State InnerOp World
  calls : List V := []

def acquire (strict : Bool) (h : World) (b : Bool) : Option Inner := do
  let v := flag b
  let (i,s) ← toObject h v
  guard (read s i iteratorKey v = some (.object iterFn))
  let (thisArg,t) ← bindThis strict s v
  let .object proto ← get t iterFn (key "prototype") | none
  let (g,u) := t.allocate {prototype:=some proto}
  return ⟨g,⟨.start (innerBody thisArg),u⟩,[]⟩

def innerNext (s : Inner) (arg : V) : Option (V × Inner) := do
  let (.normal i,t) ← GeneratorPause.invoke innerHost answer s.cursor arg | none
  return (.object i,{s with cursor:=t,calls:=List.append s.calls [arg]})

theorem innerStep {s i t arg} (ok : innerNext s arg = some (.object i,t)) :
    Generator.Resumed (GeneratorPause.ops innerHost answer arg s.id) s.cursor () (.object s.id)
      (.normal i,t.cursor) ∧ t.calls = s.calls ++ [arg] := by
  obtain ⟨⟨out,_⟩,ran,done⟩ := unpack ok
  cases out with
  | normal =>
    cases done
    exact ⟨(GeneratorPause.resumed_iff _).mpr (GeneratorPause.observed_iff.mp ran),rfl⟩
  | _ => cases done

theorem first {h receiver b t} (converted : unbox h receiver = some (b,t))
    (i : Nat) (ignored : V) :
    let s : Inner := ⟨i,⟨.start (innerBody receiver),h⟩,[]⟩
    let (answerId,after) := answer t b false
    ∃ u, innerNext s ignored = some (.object answerId,u) ∧
      u.cursor.store = after ∧ u.calls = [ignored] ∧
      ∀ sent, ∃ v, innerNext u sent =
        some (.object (answer after .undef true).1,v) ∧ v.calls = [ignored,sent] := by
  let resume : YieldDelegate.Request → Flow InnerOp :=
    fun q => .stop (GeneratorControl.injected q)
  let u : Inner :=
    ⟨i,⟨.paused resume,(answer t b false).2⟩,[ignored]⟩
  refine ⟨u,?_,rfl,rfl,fun sent => ⟨_,rfl,rfl⟩⟩
  have run : GeneratorPause.Observed innerHost answer ⟨.start (innerBody receiver),h⟩
      ignored (.normal (answer t b false).1,u.cursor) :=
    ⟨_,.step converted (.step rfl .pause),rfl⟩
  unfold innerNext
  dsimp only
  rw [GeneratorPause.observed_iff.mpr run]
  rfl

def field (s : Inner) (i : Nat) : YieldDelegate.Field → Option V
  | .next => get s.cursor.store i (key "next")
  | .done => get s.cursor.store i (key "done")
  | .value => get s.cursor.store i (key "value")
  | _ => none

def host (s : Inner) : YieldDelegate.Query → Option (YieldDelegate.Response × Inner)
  | .get i k => do return (.ok (← field s i k),s)
  | .call (.method .next) i (.object fn) [v] => do
    guard (i = s.id ∧ fn = nextFn)
    let (out,t) ← innerNext s v
    return (.ok out,t)
  | _ => none

structure Waiting where
  record : YieldDelegate.Record
  delegate : Inner

def start (s : Inner) : Option (Nat × Waiting) := do
  let r ← YieldDelegate.transact host s (.capture s.id)
  let .yield recd id := r.outcome | none
  return (id,⟨recd,r.state⟩)

def finish (w : Waiting) (input : V) : Option (V × Inner) := do
  let r ← YieldDelegate.transact host w.delegate (YieldDelegate.resume w.record ⟨.next,input⟩)
  let .normal v := r.outcome | none
  return (v,r.state)

theorem started {s i w} (ok : start s = some (i,w)) :
    ∃ events, YieldDelegate.Trace host s (.capture s.id)
      ⟨.yield w.record i,w.delegate,events⟩ := by
  obtain ⟨⟨out,t,events⟩,got,yes⟩ := unpack ok
  cases out with
  | yield => cases yes; exact ⟨_,YieldDelegate.transact_iff.mp got⟩
  | _ => cases yes

theorem finished {w input v t} (ok : finish w input = some (v,t)) :
    ∃ events, YieldDelegate.Trace host w.delegate (YieldDelegate.resume w.record ⟨.next,input⟩)
      ⟨.normal v,t,events⟩ := by
  obtain ⟨⟨out,u,events⟩,got,yes⟩ := unpack ok
  cases out with
  | normal => cases yes; exact ⟨_,YieldDelegate.transact_iff.mp got⟩
  | _ => cases yes

end JsProof.Test262.YieldRelation
