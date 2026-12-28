import Test262RegExpLexicalMatchScope

/-! Compile a fresh literal once. Later invocations recover its rule
through the receiver's object identity. Method resolution precedes
evaluation of the pure argument. The resulting heap, including every
lastIndex update and match object, is used by the next instruction. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLexicalMatch
open Objects
open TopLevel (Env)
open RegExpCursor (Method)
open RegExpContext (invoke Invoked invoked)
open RegExpModifier (createRx Entered entered)
open RegExpUnit (external)

def value (e : Env) (u : Store) : Init → Option (Objects.Value × Store)
  | .value arg => do return (← eval e arg,u)
  | .create source => do
    let (p,i,r) ← createRx u.realm source
    return (.object i,u.add i p r)
  | .exec n arg => do
    let .object i ← localValue e n | none
    let p ← find i u.slots
    guard ((Method.exec.lookup i).check u.realm.heap)
    let .primitive d ← eval e arg | none
    let (.normal answer,h) ← invoke p.rule i .exec d u.realm.heap | none
    return (external answer,u.afterCall h)

inductive ValueOf (strict : Bool) (e : Env) (u : Store) :
    Init → Objects.Value → Store → Prop where
  | copy : Evaluated strict e arg v → ValueOf strict e u (.value arg) v u
  | create : Entered u.realm source p i r → find i (u.add i p r).slots = some p →
      ValueOf strict e u (.create source) (.object i) (u.add i p r)
  | exec : Local strict e n (.object i) → find i u.slots = some p →
      (Method.exec.lookup i).Read u.realm.heap → Evaluated strict e arg (.primitive d) →
      Invoked p.rule i .exec d u.realm.heap (.normal answer,h) →
      ValueOf strict e u (.exec n arg) (external answer) (u.afterCall h)

theorem value_of (strict : Bool) (ok : value e u rhs = some (v,t)) :
    ValueOf strict e u rhs v t := by
  cases rhs with
  | value arg =>
    obtain ⟨a,seen,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .copy (evaluated strict seen)
  | create source =>
    obtain ⟨⟨p,i,r⟩,fresh,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .create (entered fresh) (inserted ..)
  | exec n arg =>
    obtain ⟨receiver,rx,more⟩ := Assign.bind_some_iff.mp ok
    cases receiver with
    | primitive | symbol => cases more
    | object i =>
      obtain ⟨p,slot,more⟩ := Assign.bind_some_iff.mp more
      obtain ⟨_,_,more⟩ := Assign.bind_some_iff.mp more
      obtain ⟨a,seen,more⟩ := Assign.bind_some_iff.mp more
      cases a with
      | object | symbol => cases more
      | primitive d =>
        obtain ⟨⟨result,h⟩,step,done⟩ := Assign.bind_some_iff.mp more
        cases result with
        | throwValue | typeError => cases done
        | normal answer =>
          cases done
          have call := invoked step
          exact .exec (local_iff.mp rx) slot call.lookup (evaluated strict seen) call

end JsProof.Test262.RegExpLexicalMatch
