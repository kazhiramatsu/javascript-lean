import Test262RegExpSymbolCallObservation

/-! Sequential var assignments use one machine. A different literal
allocates a new regexp and the previous result is overwritten only
after the new call has completed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.RegExpSymbolCall
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpExecArguments (read Saw saw)
open RegExpLiveCursor (place Placed placed safe)
open RegExpIterator (globalId functionPrototype)
open RegExpItems (objId)
open StringFlags (prototype)
open PrimitiveHome (key)
open BoxedBrand (link)
open RegExpCursor (create allocated)

structure Row where
  literal : RegExpSyntax.Literal
  input : Input
  tests : List Test
  deriving Lean.ToExpr

structure Program where
  header : Header
  rows : List Row
  deriving Lean.ToExpr

def step (b : Header) (h : World) (r : Row) : Option World := do
  let (c,u) := create r.literal h
  let g ← place u b.names.rx (.object c.id)
  if (decide (r.input.kind = b.kind) && (binding b.names.rx (.object c.id)).check g) &&
      resolve g (b.kind.path c.id) then
    let (v,t) ← invoke c r.literal.flags g r.input
    let z ← place t b.names.answer v
    if expectations b.names.answer z v r.tests then some z else none
  else none

def Step (b : Header) (h : World) (r : Row) (z : World) :=
  let (c,u) := create r.literal h
  h.node c.id = none ∧ u.node c.id = some StringFlags.literal ∧ c.code = r.literal.code ∧
    ∃ g v t, Placed u b.names.rx (.object c.id) g ∧ r.input.kind = b.kind ∧
      (binding b.names.rx (.object c.id)).Read g ∧ Resolved g (b.kind.path c.id) ∧
      Invoked c r.literal.flags g r.input v t ∧ Placed t b.names.answer v z ∧
      Observations b.names.answer z v r.tests

theorem stepped (ok : step b h r = some z) : Step b h r z := by
  have ready := allocated r.literal h
  unfold step at ok
  unfold Step
  generalize create r.literal h = pair at ready ok ⊢
  obtain ⟨c,u⟩ := pair
  obtain ⟨fresh,node,pattern⟩ := ready
  obtain ⟨g,assign,more⟩ := Assign.bind_some_iff.mp ok
  split at more
  next valid =>
    obtain ⟨name,path⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨method,used⟩ := Bool.and_eq_true_iff.mp name
    obtain ⟨⟨v,t⟩,call,next⟩ := Assign.bind_some_iff.mp more
    obtain ⟨w,write,done⟩ := Assign.bind_some_iff.mp next
    split at done
    next good =>
      cases done
      exact ⟨fresh,node,pattern,g,v,t,placed assign,of_decide_eq_true method,
        Lookup.read used,resolved path,invoked call,placed write,observed_all (invoked call) good⟩
    next => cases done
  next => cases more

def execute (b : Header) : World → List Row → Option World
  | h,[] => some h
  | h,x::xs => do execute b (← step b h x) xs

inductive Ran (b : Header) : World → List Row → World → Prop where
  | done : Ran b h [] h
  | next : Step b h x u → Ran b u xs t → Ran b h (x::xs) t

theorem ran (hit : execute b h xs = some t) : Ran b h xs t := by
  induction xs generalizing h with
  | nil => cases hit;exact .done
  | cons x xs ih =>
    obtain ⟨u,call,tail⟩ := Assign.bind_some_iff.mp hit
    exact .next (stepped call) (ih tail)

def run (p : Program) : Option World := do
  let h ← prepare p.header
  execute p.header h p.rows

def check (p : Program) := !p.rows.isEmpty && (run p).isSome

def Verified (p : Program) := p.rows.isEmpty = false ∧
  ∃ h t, Prepared p.header h ∧ Ran p.header h p.rows t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨valid,done⟩ := Bool.and_eq_true_iff.mp ok
  cases hit : run p with
  | none => rw [hit] at done;cases done
  | some t =>
    obtain ⟨h,head,worked⟩ := Assign.bind_some_iff.mp hit
    exact ⟨(by cases e : p.rows.isEmpty <;> rw [e] at valid <;> first | rfl | cases valid),h,t,
      prepared head,ran worked⟩

end JsProof.Test262.RegExpSymbolCall
