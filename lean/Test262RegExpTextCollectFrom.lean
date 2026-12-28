import Test262RegExpTextCollectNext

/-! Array.from gets the iterator via the inherited symbol, constructs a
new Array, captures next, consumes the iterator record and sets length.
No array-like or mapper path is supplied here. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextCollect
open Objects
open Objects.Iteration
open StringScripts (World State)
open RegExpTextClone (Active)

def context (a : Active) : ArrayFrom.Context :=
  {constructor := .object arrayId,items := .object a.iter.id,symbol := Symbols.Constant.iterator.id}

def buildArray (h : World) (v : Objects.Value) (size : Option Nat) :=
  if v = .object arrayId ∧ size = none then ArrayFrom.arrayTarget arrayProto h size else none

def factory (a : Active) : ArrayFrom.Ops State :=
  ⟨hooks a,fun _ _ => none,buildArray,ArrayFrom.arrayDefine,ArrayFrom.arrayLength⟩

theorem built (ok : buildArray h v size = some out) :
    let obj := Arrays.build (some arrayProto) 0 []
    v = .object arrayId ∧ size = none ∧ Arrays.Constructs (some arrayProto) [] (some obj) ∧
    out = (.normal (h.allocate obj).1,(h.allocate obj).2) := by
  unfold buildArray at ok
  split at ok
  next yes =>
    rw [yes.2] at ok
    exact ⟨yes.1,yes.2,ArrayFrom.array_built ok⟩
  next => cases ok

def bound (a : Active) := 3 * a.iter.source.length + 16

def collect (a : Active) (h : World) : Option (ObjectId × World) := do
  let ⟨.complete,.normal (.object i),t⟩ ←
    ArrayFrom.run (context a) (factory a) (bound a) h .start | none
  guard (i = h.nodes.length)
  return (i,t)

def Collected (a : Active) (h : World) (i : ObjectId) (t : World) :=
  ArrayFrom.Runs (context a) (factory a) h .start ⟨.complete,.normal (.object i),t⟩ ∧
    i = h.nodes.length ∧ h.node i = none

theorem collected (ok : collect a h = some (i,t)) : Collected a h i t := by
  obtain ⟨out,steps,last⟩ := Assign.bind_some_iff.mp ok
  split at last
  next j u =>
    obtain ⟨_,valid,done⟩ := Assign.bind_some_iff.mp last
    cases done
    unfold guard at valid
    split at valid
    next yes =>
      refine ⟨ArrayFrom.sound steps,yes,?_⟩
      rw [yes]
      exact h.allocate_fresh {}
    next => cases valid
  next => cases last

end JsProof.Test262.RegExpTextCollect
