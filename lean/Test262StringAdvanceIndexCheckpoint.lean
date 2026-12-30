import Test262StringAdvanceIndexCuts

/-! Split a single observation at the standard hook and at the returned value. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
namespace JsProof.Test262.StringAdvanceIndex
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpTemplate (text)
open RegExpCore (Code Pattern)
open RegExpProtocol (Instance)
open StringProtocolOverride (protocol site)
open StringNormalArgument (method found)
open Objects.Strings
open RegExpSetSite (Literal Entered createRx entered)


structure Plan where
  id : ObjectId
  literal : Literal
  code : Code
  deriving Lean.ToExpr

def Plan.atHeap (p : Plan) (u : Realm) : Frame := ⟨p.id,p.literal,p.code,u.scope⟩

def ready (r : Realm) (q : Row) : Option (Plan × Realm) := do
  let h ← method (site q.action.kind) r.heap (text q.subject)
  let x ← delimit q.source
  let (p,i,u) ← createRx language {r with heap := h} x
  guard (RegExpUnicode.allowed p q.subject && q.action.allowed)
  let t ← fetch ⟨i,x,p,u.scope⟩ q.action q.subject u.heap
  return (⟨i,x,p⟩,{u with heap := t})

def applyTo (p : Plan) (r : Realm) (q : Row) :=
  evaluate (p.atHeap r) q.action r.heap (text q.subject)

def observe (r : Realm) (v : Objects.Value) (q : Row) : Option Realm := do
  let t ← inspect r.heap v q.expected
  return {r with heap := t}

theorem checked (x : Ticket) (q : Row) (p : Plan) (u : Ticket) (v : Objects.Value)
    (t y : Ticket) (started : ready (restart x) q = some (p,restart u))
    (acted : applyTo p (restart u) q = some (.normal v,(restart t).heap))
    (scope : (restart u).scope = (restart t).scope)
    (saw : observe (restart t) v q = result y) : part x [q] = result y := by
  have single : step (restart x) q = result y := by
    obtain ⟨h,read,rest⟩ := Assign.bind_some_iff.mp started
    obtain ⟨a,source,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨c,i,r⟩,created,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,ok,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨w,get,done⟩ := Assign.bind_some_iff.mp rest
    have same := Option.some.inj done
    obtain ⟨claim,primed⟩ := Prod.mk.inj same
    rw [← claim,← primed] at acted
    rw [← primed] at scope
    have invoked : invoke ⟨i,a,c,r.scope⟩ q.action q.subject r.heap =
        some (v,(restart t).heap) :=
      Assign.bind_some_iff.mpr ⟨_,get,Assign.bind_some_iff.mpr ⟨_,acted,rfl⟩⟩
    obtain ⟨last,test,finish⟩ := Assign.bind_some_iff.mp saw
    have hscope : r.scope = (restart t).scope := scope
    refine Assign.bind_some_iff.mpr ⟨_,read,Assign.bind_some_iff.mpr ⟨_,source,
      Assign.bind_some_iff.mpr ⟨_,created,Assign.bind_some_iff.mpr ⟨_,ok,
      Assign.bind_some_iff.mpr ⟨_,invoked,Assign.bind_some_iff.mpr ⟨_,test,?_⟩⟩⟩⟩⟩⟩
    change some (StringFlags.Realm.mk last r.scope) = _
    rw [hscope]
    exact finish
  exact Assign.bind_some_iff.mpr ⟨_,single,rfl⟩

end JsProof.Test262.StringAdvanceIndex
