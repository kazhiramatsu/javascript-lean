import Test262StringRawRealm

/-! Ordinary bags and arrays are separate. Numeric keys do not
synthesize length on a bag, and a one-number array literal keeps its
single element. Duplicate keys are outside the source profile. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringRaw
open Objects
open StringScripts (World proto)
open StringCalls (Input)

abbrev Entries := List (Key × Input)

def fields (i : ObjectId) (h : World) : Entries → Option World
  | [] => some h
  | (k,x)::xs => do
    let (v,t) ← x.eval h
    let o ← t.node i
    if o.own k = none then fields i (t.setNode i (o.put k (.fresh v))) xs else none

inductive Built (i : ObjectId) : World → Entries → World → Prop where
  | done : Built i h [] h
  | add : Input.eval x h = some (v,t) → t.node i = some o → o.own k = none →
      Built i (t.setNode i (o.put k (.fresh v))) xs u → Built i h ((k,x)::xs) u

theorem built (ok : fields i h xs = some u) : Built i h xs u := by
  induction xs generalizing h with
  | nil => cases ok;exact .done
  | cons field xs ih =>
    obtain ⟨k,x⟩ := field
    obtain ⟨⟨v,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨o,node,done⟩ := Assign.bind_some_iff.mp rest
    split at done
    next new => exact .add first node new (ih done)
    next => cases done

inductive Bag where
  | input (x : Input)
  | fields (entries : Entries)
  | array (xs : List Input)
  deriving Repr, Lean.ToExpr

def bag (h : World) : Bag → Option (Objects.Value × World)
  | .input x => x.eval h
  | .fields xs => do
    let (i,t) := h.allocate (proto 0)
    return (.object i,← fields i t xs)
  | .array xs => do
    let (i,t) := h.allocate (proto 1)
    let (vs,u) ← StringCalls.args xs t
    let o ← Arrays.literal (some 1) (vs.map some)
    return (.object i,u.setNode i o)

inductive Created (h : World) : Bag → Objects.Value → World → Prop where
  | input : Input.eval x h = some (v,t) → Created h (.input x) v t
  | fields : h.allocate (proto 0) = (i,t) → h.node i = none → Built i t xs u →
      Created h (.fields xs) (.object i) u
  | array : h.allocate (proto 1) = (i,t) → h.node i = none →
      StringCalls.Arguments xs t vs u → Arrays.literal (some 1) (vs.map some) = some o →
      Arrays.lengthOf o = some (vs.length,true) →
      Created h (.array xs) (.object i) (u.setNode i o)

theorem created (ok : bag h x = some (v,t)) : Created h x v t := by
  cases x with
  | input => exact .input ok
  | fields =>
    obtain ⟨u,steps,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .fields rfl (h.allocate_fresh (proto 0)) (built steps)
  | array =>
    obtain ⟨⟨vs,u⟩,args,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨o,slots,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    have n := (Arrays.literal_length slots).1
    rw [List.length_map] at n
    exact .array rfl (h.allocate_fresh (proto 1)) (StringCalls.evaluated args) slots n

inductive Template where
  | direct (value : Input)
  | wrapper (value : Bag)
  deriving Repr, Lean.ToExpr

def template (h : World) : Template → Option (Objects.Value × World)
  | .direct x => x.eval h
  | .wrapper x => do
    let (i,t) := h.allocate (proto 0)
    let (v,u) ← bag t x
    let o ← u.node i
    if o.own Objects.StringRaw.rawKey = none then
      return (.object i,u.setNode i (o.put Objects.StringRaw.rawKey (.fresh v)))
    else none

inductive Evaluated (h : World) : Template → Objects.Value → World → Prop where
  | direct : Input.eval x h = some (v,t) → Evaluated h (.direct x) v t
  | wrapper : h.allocate (proto 0) = (i,t) → h.node i = none → Created t x v u →
      u.node i = some o → o.own Objects.StringRaw.rawKey = none →
      Evaluated h (.wrapper x) (.object i) (u.setNode i (o.put Objects.StringRaw.rawKey (.fresh v)))

theorem evaluated (ok : template h x = some (v,t)) : Evaluated h x v t := by
  cases x with
  | direct => exact .direct ok
  | wrapper =>
    obtain ⟨⟨r,u⟩,inner,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨o,node,done⟩ := Assign.bind_some_iff.mp rest
    split at done
    next fresh =>
      cases done
      exact .wrapper rfl (h.allocate_fresh (proto 0)) (created inner) node fresh
    next => cases done

end JsProof.Test262.StringRaw
