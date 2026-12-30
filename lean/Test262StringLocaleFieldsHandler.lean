import Test262StringLocaleFieldsIndex

/-! Bind the thrown value and skip the rest of the try block. A
conversion exception bypasses TransformCase for every locale host. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringLocaleFields
open Objects
open StringScripts (World evaluate)
open Values (Text)
open StringLocale (initial site)
open StringCast (Frame)
open StringScripts (State)
open StringCaseChecks (Loop)

structure Handler where
  name : String
  fields : StringCast.Fields
  direction : Strings.Casing.Direction
  result : String
  binder : String
  expected : Text
  deriving Lean.ToExpr

def Handler.start (p : Handler) : Frame :=
  ({heap := initial} : Frame).write p.result .undef

def Handler.run (p : Handler) : Option World := do
  let (v,x) ← StringCast.load p.start (.object p.fields)
  let m := site p.direction
  let base := (x.write p.name v).heap
  let t ← StringMethodLoan.transfer m base (.binding p.name)
  let self ← t.extra.read p.name
  let (.normal fn,u) ← m.lookup t self | none
  if fn = m.value then
    let ops := (StringCast.ops x.methods).strings
    let (.error (.thrown (.primitive (.text message))),z) ← Strings.LocaleCase.run Strings.LocaleCase.admitted p.direction ops u self
      | none
    if message = p.expected ∧ z.extra.read p.result = some .undef ∧
        z.extra.read p.binder = none then return z else none
  else none

def Thrown (ops : Strings.Ops State) (h : World) (self : Objects.Value)
    (message : Text) (z : World) :=
  Strings.nullish self = false ∧ Strings.Coerced ops h self .string ops.codec.asText
    (.throwValue (.primitive (.text message)),z)

theorem thrown (hit : Strings.LocaleCase.run Strings.LocaleCase.admitted d ops h self =
    some (.error (.thrown (.primitive (.text message))),z)) :
    Thrown ops h self message z := by
  cases Strings.Entrance.stopped_iff.mp (Strings.LocaleCase.failure_iff.mp hit) with
  | thrown nonnull cast => exact ⟨nonnull,cast⟩
  | receiver _ _ arg => cases arg

def Handler.Passed (p : Handler) (z : World) :=
  ∃ v x t self u, StringCast.Initialized p.start (.object p.fields) v x ∧
    StringMethodLoan.Transferred (site p.direction) (x.write p.name v).heap (.binding p.name) t ∧
    t.extra.read p.name = some self ∧
    StringMethodLoan.Resolved (site p.direction) t self u ∧
    Thrown (StringCast.ops x.methods).strings u self p.expected z ∧
    (∀ host, Strings.LocaleCase.execute host p.direction (StringCast.ops x.methods).strings u self =
      some (.error (.thrown (.primitive (.text p.expected))),z)) ∧
    z.extra.read p.result = some .undef ∧
    ((Frame.mk z x.methods).write p.binder (.primitive (.text p.expected))).heap.extra.read
      p.binder = some (.primitive (.text p.expected)) ∧
    Harness.strict (.text p.expected) (.text p.expected) = true ∧ z.extra.read p.binder = none

theorem Handler.passed {p : Handler} (ok : p.run = some final) : p.Passed final := by
  obtain ⟨⟨v,x⟩,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,assigned,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨self,base,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨read,look,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next fn u =>
    split at rest
    next eq =>
      subst fn
      obtain ⟨answer,call,done⟩ := Assign.bind_some_iff.mp rest
      split at done
      next message z =>
        split at done
        next same =>
          cases done
          rw [same.1] at call
          exact ⟨v,x,t,self,u,StringCast.initialized init,StringMethodLoan.transferred assigned,
            base,StringMethodLoan.resolved look,thrown call,Strings.LocaleCase.failure call,same.2.1,StringCast.read_back _ _ _,
            decide_eq_true rfl,same.2.2⟩
        next => cases done
      next => cases done
    next => cases rest
  next => cases rest


inductive Program where
  | loop (p : Loop)
  | handler (p : Handler)
  | pair (p : Pair)
  deriving Lean.ToExpr

def check : Program → Bool
  | .loop p => (loopRun p).isSome
  | .handler p => p.run.isSome
  | .pair p => pairCheck p

def direction : Program → Strings.Casing.Direction
  | .loop p => p.direction
  | .handler p => p.direction
  | .pair p => p.direction

def Verified (p : Program) :=
  (StringLocale.Listed (direction p) ∧
    StringMethodLoan.Resolved (site (direction p)) initial (.object StringCalls.origin) initial) ∧
  match p with
  | .loop l => Looped l
  | .handler c => ∃ z, c.Passed z
  | .pair p => Indexed p

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  refine ⟨StringLocale.installed _,?_⟩
  cases p with
  | pair p => exact indexed_ok ok
  | loop l =>
    rw [check] at ok
    cases eq : loopRun l with
    | none => rw [eq] at ok; cases ok
    | some _ => exact looped eq
  | handler c =>
    rw [check] at ok
    cases eq : c.run with
    | none => rw [eq] at ok; cases ok
    | some z => exact ⟨z,c.passed eq⟩

end JsProof.Test262.StringLocaleFields
