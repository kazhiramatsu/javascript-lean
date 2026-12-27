import Test262StringReplacerPrepare

/-! The replacer is an ordinary function with two distinct simple
parameters. No binding or argument index is written. Both mapped
and unmapped arguments objects expose the same own length. The
receiver of the callback is an object in both Script modes. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringReplacer
open Objects
open Values (Datum)
open StringScripts (World State)
open Strings.Protocol (Input)
open StringPoison (Frame)

inductive Ref where
  | pattern | receiver | replacement
  deriving Repr, Lean.ToExpr

structure Body where
  this : Ref
  first : Ref
  second : Ref
  length : Nat
  result : Datum
  deriving Repr, Lean.ToExpr

def Context.frame (x : Context) := x.args.frame
def Context.request (x : Context) : Input :=
  ⟨.replaceAll,.object x.args.receiver,.object x.pattern,.object x.args.replacement⟩

def Context.resolve (x : Context) : Ref → Objects.Value
  | .pattern => .object x.pattern
  | .receiver => .object x.args.receiver
  | .replacement => .object x.args.replacement

def Context.finish (x : Context) (h : World) :=
  StringFlags.tick (h.allocate (StringHook.object x.request.actuals)).2

def expect (x : Context) (b : Body) :=
  x.request.pattern = x.resolve b.this ∧
  x.request.receiver = x.resolve b.first ∧
  x.request.extra = x.resolve b.second ∧
  x.request.actuals.length = b.length

instance : Decidable (expect x b) := by unfold expect; infer_instance

/-- The helper compares this, the two arguments, then the arity.
On a failed object comparison it tries to print the actual value first.
A string thrown by that conversion has no TypeError name. It escapes
before formatting the expected value or constructing a Test262Error. -/
def mismatch (x : Context) (b : Body) (this : Objects.Value)
    (args : List Objects.Value) : Option Objects.Value :=
  if this ≠ x.resolve b.this then some this
  else match args with
    | [a,c] =>
      if a ≠ x.resolve b.first then some a
      else if c ≠ x.resolve b.second then some c
      else none
    | _ => none

def abruptFormat (x : Context) (h : World) (v : Objects.Value) : Option (Values.Text × World) :=
  match Strings.toText (StringPoison.ops x.frame).strings h v with
  | some (.throwValue (.primitive (.text why)),t) => some (why,t)
  | _ => none

/-- The final branch models rejection without claiming a specific
diagnostic when the first conversion did not throw a string. -/
def failure (x : Context) (b : Body) (t : World) (this : Objects.Value)
    (args : List Objects.Value) : Outcome State Objects.Value :=
  match (mismatch x b this args).bind (abruptFormat x t) with
  | some (why,u) => (.throwValue (.primitive (.text why)),u)
  | none => StringScripts.raiseError t

theorem failure_not_normal {x b t this args v u} :
    failure x b t this args ≠ (.normal v,u) := by
  rw [failure]
  split <;> intro h <;> cases h

def applyBody (x : Context) (b : Body) (h : World) (this : Objects.Value)
    (args : List Objects.Value) : Outcome State Objects.Value :=
  let t := (h.allocate (StringHook.object args)).2
  if this = x.resolve b.this ∧ args = [x.resolve b.first,x.resolve b.second] ∧
      args.length = b.length then (.normal (.primitive b.result),StringFlags.tick t)
  else failure x b t this args

def ops (x : Context) (b : Body) : Strings.Protocol.Ops State :=
  let base := StringPoison.ops x.frame
  {base with
    strings.conversion.callable := fun h f =>
      decide (f = .object x.function) || base.strings.conversion.callable h f
    strings.conversion.call := fun h f v args =>
      if f = .object x.function then some (applyBody x b h v args)
      else base.strings.conversion.call h f v args}

theorem actuals (x : Context) :
    x.request.pattern = .object x.pattern ∧
    x.request.actuals = [.object x.args.receiver,.object x.args.replacement] := ⟨rfl,rfl⟩

theorem body_iff {x : Context} {b : Body} {h : World} :
    applyBody x b h x.request.pattern x.request.actuals =
      (.normal (.primitive b.result),x.finish h) ↔ expect x b := by
  rw [applyBody]
  dsimp only
  split
  next good =>
    obtain ⟨recv,both,size⟩ := good
    obtain ⟨first,tail⟩ := List.cons.inj both
    exact ⟨fun _ => ⟨recv,first,(List.cons.inj tail).1,size⟩,fun _ => rfl⟩
  next bad =>
    constructor
    · intro impossible; exact False.elim (failure_not_normal impossible)
    · rintro ⟨recv,first,second,size⟩
      apply False.elim
      apply bad
      exact ⟨recv,show [x.request.receiver,x.request.extra] = _ by rw [first,second],size⟩

structure Called (x : Context) (b : Body) (h t : World) : Prop where
  expected : expect x b
  arity : x.request.actuals.length = 2
  fresh : h.node h.nodes.length = none
  length : Get StringScripts.getter t h.nodes.length Assign.lengthKey
    (.object h.nodes.length) 3 (.normal (.primitive (.number (.ofNat b.length))),t)
  counted : t.extra.count "called" = h.extra.count "called" + 1
  reached : (ops x b).strings.conversion.call h (.object x.function)
    x.request.pattern x.request.actuals = some (.normal (.primitive b.result),t)

theorem called (good : expect x b) (h : World) : Called x b h (x.finish h) := by
  refine ⟨good,rfl,h.allocate_fresh (StringHook.object x.request.actuals),?_,rfl,?_⟩
  · rw [← good.2.2.2]
    exact StringHook.length (h.node_allocate (StringHook.object x.request.actuals))
  · change (if (Objects.Value.object x.function) = .object x.function then
      some (applyBody x b h x.request.pattern x.request.actuals) else _) = _
    rw [ite_eq_left rfl,body_iff.mpr good]

end JsProof.Test262.StringReplacer
