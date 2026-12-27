import Test262StringNonCallableReadback

/-! Calls have disjoint local variables. No argument escapes or aliases
the next invocation. A single verified preflight can be instantiated
with every admitted argument and with any fresh symbol identity. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringNonCallable
open Objects
open Values (Datum Text)

inductive Arg where
  | datum (d : Datum)
  | symbol
  deriving Repr, Lean.ToExpr

def Arg.value (id : SymbolId) : Arg → Objects.Value
  | .datum d => .primitive d
  | .symbol => .symbol id

def Arg.supported (a : Arg) := !Strings.nullish (a.value 0)

structure Program where
  typeName : Text
  body : Body
  args : List Arg
  deriving Repr, Lean.ToExpr

def check (p : Program) :=
  p.body.rx.valid && p.body.method.global && !p.args.isEmpty && p.args.all Arg.supported &&
    decide (p.typeName = Assignments.ascii "function" ∧ p.body.count = 1) &&
    (prepare p.body).isSome

structure Called (b : Body) (x : Frame) (v : Objects.Value) : Prop where
  read : Get (getter x v) x.ready x.id b.key (.object x.id) 3 (.normal v,StringFlags.tick x.ready)
  present : Strings.nullish v = false
  nonCallable : StringFlags.callable (StringFlags.tick x.ready) v = false
  outcome : ∀ ed, Strings.Protocol.Executed ed (ops b x v) (b.input x.id)
    x.installed.heap (.typeError,StringFlags.tick x.ready)
  count : (StringFlags.tick x.ready).extra.count "called" = b.count

theorem called {a : Arg} (setup : Prepared b x) (g : b.method.global = true)
    (once : b.count = 1) (input : a.supported = true) (id : SymbolId) :
    Called b x (a.value id) := by
  have present : Strings.nullish (a.value id) = false := by
    rw [Arg.supported,Bool.not_eq_true'] at input
    cases a with
    | datum _ => exact input
    | symbol => rfl
  have bad : StringFlags.callable (StringFlags.tick x.ready) (a.value id) = false := by
    cases a <;> rfl
  refine ⟨lookup setup _,present,bad,invalid setup g present bad,?_⟩
  rw [StringFlags.ticked,setup.initialCount,once]

def Verified (p : Program) :=
  StringEdition.Listed p.body.method ∧ p.typeName = Assignments.ascii "function" ∧
    p.body.rx.valid = true ∧ p.body.method.global = true ∧
    StringScripts.matchKey ≠ p.body.key ∧ p.args.isEmpty = false ∧
    ∃ x, Prepared p.body x ∧ BigIntMethod.Visits
      (fun arg : Arg => ∀ id, Called p.body x (arg.value id)) p.args

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨valid,global⟩,nonempty⟩,args⟩,typeOk,once⟩,done⟩ := ok
  cases hit : prepare p.body with
  | none => rw [hit] at done; cases done
  | some x =>
    have setup := prepared hit
    exact ⟨StringEdition.listed _,typeOk,valid,global,separate _ global,nonempty,
      x,setup,BigIntMethod.all (fun _ ok => called setup global once ok) args⟩

end JsProof.Test262.StringNonCallable
