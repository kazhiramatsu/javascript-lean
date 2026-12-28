import Test262RegExpLegacyPattern
import ObjectGlobalVarWrite

/-! A Script with one optional hoisted var and direct or saved calls.
The previous global value participates in every PutValue. Literal
allocation, exec/test and assertion reads share the threaded heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLegacyMatch
open Objects
open StringScripts (World getter)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpContext (Literal invoke Invoked invoked project)
open RegExpLiteral (Call Goal observe Observed observed)

structure Row where
  pattern : Literal
  call : Call
  saved : Bool
  deriving Lean.ToExpr

structure Frame where
  prior : Objects.Value
  heap : World

def place (name : Option String) (old v : Objects.Value) (h : World) : Option Frame :=
  match name with
  | none => some ⟨old,h⟩
  | some k => do return ⟨v,← GlobalVar.write globalId h (key k) old v⟩

inductive Placed (old v : Objects.Value) (h : World) : Option String → Frame → Prop where
  | direct : Placed old v h none ⟨old,h⟩
  | saved : (∀ strict, GlobalVar.Assigned globalId getter strict h (key k) old v t) →
      Placed old v h (some k) ⟨v,t⟩

theorem placed (ok : place name old v h = some t) : Placed old v h name t := by
  cases name with
  | none => cases ok;exact .direct
  | some k =>
    obtain ⟨w,put,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .saved (GlobalVar.assigned getter put)

def Row.target (r : Row) (name : Option String) := if r.saved then name else none

def Row.fresh (r : Row) (h : World) := StringFlags.create ⟨h,{}⟩ r.pattern.flags

def step (name : Option String) (x : Frame) (r : Row) : Option Frame := do
  let (i,t) := r.fresh x.heap
  let c := r.call
  let (.normal a,h) ← invoke r.pattern.rule i c.method c.input t.heap | none
  let y ← place (r.target name) x.prior (project c.method a) h
  let u ← observe y.heap (project c.method a) c.goal
  return ⟨y.prior,u⟩

def Step (name : Option String) (x : Frame) (r : Row) (z : Frame) :=
  let (i,t) := r.fresh x.heap
  let c := r.call
  x.heap.node i = none ∧ t.heap.node i = some StringFlags.literal ∧
  StringFlags.original t.scope i = some r.pattern.flags ∧
  ∃ a h y, Invoked r.pattern.rule i c.method c.input t.heap (.normal a,h) ∧
    Placed x.prior (project c.method a) h (r.target name) y ∧
    Observed y.heap (project c.method a) c.goal z.heap ∧ z.prior = y.prior

theorem stepped (ok : step name x r = some z) : Step name x r z := by
  obtain ⟨⟨a,h⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
  cases a with
  | typeError | throwValue => cases rest
  | normal value =>
    obtain ⟨y,set,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨w,asserted,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    have new := StringFlags.fresh ⟨x.heap,{}⟩ r.pattern.flags
    exact ⟨new.1,new.2.1,new.2.2.1,value,h,y,invoked got,placed set,observed asserted,rfl⟩

end JsProof.Test262.RegExpLegacyMatch
