import Test262StringPatternOrderObjects
import Test262StringPatternOrderEffects
import Test262StringPatternObjectInput

/-! Bind the two ordinary operands before boxing the subject, resolve
the method, evaluate a possible function argument, then dispatch. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringPatternOrder
open Objects
open StringScripts (State World)
open Values (Text)
open StringSplitOrder (Entries Methods protocol)
open StringPatternObject (receive Received received)
open StringPatternBorrow (Frame)

structure Setup where
  query : Entries
  replacement : Second
  subject : Text
  boxed : Bool
  deriving Lean.ToExpr

def receiver (v : Objects.Value) : Frame :=
  let base := match v with
    | .object i => i
    | _ => StringPattern.stringProto
  ⟨v,base,none⟩

structure Invocation where
  self : Objects.Value
  search : ObjectId
  replacement : Objects.Value
  methods : Methods

def prepare (p : Setup) : Option (Invocation × World) := do
  let (a,h) ← allocate p.query p.replacement
  let (v,t) ← receive p.subject h p.boxed
  let u ← StringPatternBorrow.select (receiver v) .replace t
  let (y,w,fs) := argument u a.methods a.supply
  return (⟨v,a.search,y,fs⟩,w)

def Prepared (p : Setup) (x : Invocation) (w : World) :=
  ∃ a h t u, Allocated p.query p.replacement a h ∧
    Received p.subject h p.boxed x.self t ∧
    StringPatternBorrow.Selected (receiver x.self) .replace t u ∧
    argument u a.methods a.supply = (x.replacement,w,x.methods) ∧ x.search = a.search

theorem prepared (ok : prepare p = some (x,w)) : Prepared p x w := by
  obtain ⟨⟨a,h⟩,objects,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,t⟩,recv,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,lookup,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨a,h,t,u,allocated objects,received recv,StringPatternBorrow.selected lookup,rfl,rfl⟩

def Invocation.request (x : Invocation) : Strings.Replacement.Request :=
  ⟨.once,x.self,.object x.search,x.replacement⟩

def run (p : Setup) : Option (Strings.Functional.Trace State) := do
  let (x,h) ← prepare p
  Strings.Replacement.dispatch .tc39_3009 (protocol x.methods) x.request h

def Runs (p : Setup) (out : Strings.Functional.Trace State) :=
  ∃ x h, Prepared p x h ∧
    ∀ ed, Strings.Replacement.Dispatched ed (protocol x.methods) x.request h out

theorem runs (ok : run p = some out) : Runs p out := by
  obtain ⟨⟨x,h⟩,ready,done⟩ := Assign.bind_some_iff.mp ok
  exact ⟨x,h,prepared ready,both done⟩

end JsProof.Test262.StringPatternOrder
