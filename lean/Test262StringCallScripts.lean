import Test262StringCallApply

/-! In the historical Script form, strict disequality guards a throw.
The diagnostic expression is parsed but need never run on a verified
path. SameValue assertions use a different zero and NaN comparison. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCalls
open Objects
open Values (Datum Text)
open StringScripts (World Eval)

def typeName : Datum → String
  | .undef => "undefined"
  | .null => "object"
  | .number _ => "number"
  | .text _ => "string"
  | .flag _ => "boolean"
  | .big _ => "bigint"

def combine : Datum → Datum → Option Datum
  | .text a,.text b =>
      if a.length + b.length ≤ 9007199254740991 then some (.text (a ++ b)) else none
  | _,_ => none

def more (a : Datum) : List Chain → Eval Datum
  | [] => fun h => some (a,h)
  | x :: xs => fun h => do
    let (d,t) ← x.run h
    let b ← combine a d
    more b xs t

inductive Combined : Datum → List Chain → World → Datum → World → Prop where
  | done : Combined a [] h a h
  | next : Called x h d t → combine a d = some b → Combined b xs t v u →
      Combined a (x :: xs) h v u

theorem combined (ok : more a xs h = some (v,u)) : Combined a xs h v u := by
  induction xs generalizing h a with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨⟨d,t⟩,step,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨b,merged,tail⟩ := Assign.bind_some_iff.mp rest
    exact .next (called step) merged (ih tail)

inductive Test where
  | strict (expected : Datum)
  | same (expected : Datum)
  deriving Repr, Lean.ToExpr

def Test.check (actual : Datum) : Test → Bool
  | .strict expected => Harness.strict actual expected
  | .same expected => Harness.same actual expected

def Test.Holds (actual : Datum) : Test → Prop
  | .strict expected => (!Harness.strict actual expected) = false
  | .same expected => actual = expected

theorem Test.holds (ok : Test.check actual checkKind = true) : Test.Holds actual checkKind := by
  cases checkKind with
  | strict expected =>
    change Harness.strict actual expected = true at ok
    rw [Holds,ok];rfl
  | same => exact (Harness.same_iff _ _).mp ok

structure Observation where
  inspectType : Bool
  head : Chain
  rest : List Chain
  test : Test
  deriving Repr, Lean.ToExpr

def observe (inspect : Bool) (d : Datum) : Datum :=
  if inspect then .text (Assignments.ascii (typeName d)) else d

def compare (h : World) (o : Observation) : Option World := do
  let (d,t) ← o.head.run h
  let (v,u) ← more (observe o.inspectType d) o.rest t
  if o.test.check v then return u else none

def Observed (h : World) (o : Observation) (u : World) :=
  ∃ d t v, Called o.head h d t ∧ Combined (observe o.inspectType d) o.rest t v u ∧
    o.test.Holds v

theorem observed (ok : compare h o = some final) : Observed h o final := by
  obtain ⟨⟨d,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,u⟩,tail,done⟩ := Assign.bind_some_iff.mp rest
  dsimp only at done
  split at done
  next success =>
    cases done
    exact ⟨d,t,v,called first,combined tail,Test.holds success⟩
  next => cases done

inductive Statement where
  | bind (name : String) (init : Input)
  | transfer (target : Target) (method : Method)
  | observe (o : Observation)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def remember (name : String) (v : Objects.Value) (t : World) : World :=
  {t with extra.locals := ⟨name,v,false⟩ :: t.extra.locals}

def step (h : World) : Statement → Option World
  | .bind name x => do
    let (v,t) ← x.eval h
    return remember name v t
  | .transfer target m => borrow h target m
  | .observe o => compare h o

inductive Step (h : World) : Statement → World → Prop where
  | bind : Input.eval x h = some (v,t) → Step h (.bind name x) (remember name v t)
  | transfer : Borrow h target m t → Step h (.transfer target m) t
  | observe : Observed h o t → Step h (.observe o) t

theorem step_sound (ok : step h stmt = some t) : Step h stmt t := by
  cases stmt with
  | bind =>
    obtain ⟨⟨v,u⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .bind hit
  | transfer => exact .transfer (borrowed ok)
  | observe => exact .observe (observed ok)

def run (h : World) : Program → Option World
  | [] => some h
  | x :: xs => (step h x).bind (fun t => run t xs)

inductive Runs : World → Program → World → Prop where
  | nil : Runs h [] h
  | cons : Step h x t → Runs t xs final → Runs h (x :: xs) final

theorem runs (ok : run h xs = some t) : Runs h xs t := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨u,hit,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (step_sound hit) (ih rest)

def observes (p : Program) := p.any (fun x => match x with | .observe _ => true | _ => false)

def check (p : Program) := observes p && (run initial p).isSome
def Verified (p : Program) :=
  (∀ m : Method, Properties.Method.mk ["String","prototype"] m.name m.name m.arity ∈
    Properties.standard "String") ∧ observes p = true ∧ ∃ final, Runs initial p final

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨yes,done⟩ := Bool.and_eq_true _ _ |>.mp ok
  refine ⟨specified,yes,?_⟩
  cases hit : run initial p with
  | none => rw [hit] at done;cases done
  | some final => exact ⟨final,runs hit⟩

end JsProof.Test262.StringCalls
