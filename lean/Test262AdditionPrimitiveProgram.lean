import Test262AdditionPrimitiveLaws

/-!
An addition assertion accepts exactly its expected exception class or normal SameValue result. The post-call heap, including any abrupt effects, continues into subsequent statements. Throwing callbacks do not reset the log.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AdditionPrimitive
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num str)
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken numberToken)

inductive Atom where
  | number (n : Nat)
  | text (s : Text)
  | first | second | symbol
  deriving Repr, Lean.ToExpr

def Atom.value : Atom → V
  | .number n => num n
  | .text s => .primitive (.text s)
  | .first => .object 4
  | .second => .object 5
  | .symbol => .symbol primitive

inductive Payload where
  | data (value : Atom)
  | ordinary
  | arguments
  deriving Repr, Lean.ToExpr

def allocate (h : Store) (o : Object) :=
  let (i,t) := h.allocate o
  assign t (.object i)

def Payload.write (h : Store) : Payload → Store
  | .data v => assign h v.value
  | .ordinary => allocate h blank
  | .arguments => allocate h (Arguments.visible 0 [])

inductive Field where
  | log | count | receiver (left : Bool) | length (left : Bool) | first (left : Bool)
  deriving Repr, Lean.ToExpr

def capture (h : Store) (left : Bool) := if left then h.extra.left else h.extra.right

def argument (h : Store) (left : Bool) (name : Key) : Option V := do
  let id := (← capture h left).arguments
  let (.normal v,_) ← Objects.get inactive h id name (.object id) 1 | none
  pure v

def Field.read (h : Store) : Field → Option V
  | .log => some (.primitive (.text h.extra.log))
  | .count => some (num h.extra.count)
  | .receiver left => (capture h left).map Capture.self
  | .length left => argument h left Assign.lengthKey
  | .first left => argument h left (Assign.indexKey 0)

inductive Expect where
  | ignored
  | same (v : Atom)
  | typeError | testError
  deriving Repr, Lean.ToExpr

def Expect.accepts : Expect → Answer → Bool
  | .ignored,(.normal _,_) => true
  | .same atom,(.normal v,_) => Properties.same v atom.value
  | .typeError,(.typeError,_) => true
  | .testError,(.throwValue (.object i),h) => AdditionPrimitive.testError h i
  | _,_ => false

inductive Action where
  | reset
  | store (value : Payload)
  | add (left right : Atom) (expect : Expect)
  | same (f : Field) (expected : Atom)
  deriving Repr, Lean.ToExpr

def step (h : Store) : Action → Option Store
  | .reset => some (reset h)
  | .store v => some (v.write h)
  | .add a b e => do
    let out ← add h a.value b.value
    if e.accepts out then some out.2 else none
  | .same f expected => do
    let actual ← f.read h
    if Properties.same actual expected.value then some h else none

inductive Did (h : Store) : Action → Store → Prop where
  | reset : Did h .reset (AdditionPrimitive.reset h)
  | store {v : Payload} : Did h (.store v) (v.write h)
  | add {a b : Atom} {e : Expect} : Added h a.value b.value out → e.accepts out = true →
      Did h (.add a b e) out.2
  | same {f : Field} {atom : Atom} : f.read h = some v → Properties.same v atom.value = true →
      Did h (.same f atom) h

theorem step_iff : step h a = some t ↔ Did h a t := by
  constructor
  · intro ok
    cases a with
    | reset => cases ok; exact .reset
    | store _ => cases ok; exact .store
    | add _ _ _ =>
      obtain ⟨out,run,after⟩ := Assign.bind_some_iff.mp ok
      split at after
      next expected => cases after; exact .add (addition.mp run) expected
      next => contradiction
    | same _ _ =>
      obtain ⟨v,read,after⟩ := Assign.bind_some_iff.mp ok
      split at after
      next expected => cases after; exact .same read expected
      next => contradiction
  · intro done
    cases done with
    | reset | store => rfl
    | add run expected =>
      rw [step,addition.mpr run]
      dsimp only [Bind.bind,Option.bind]
      rw [expected]
      rfl
    | same read expected =>
      rw [step,read]
      dsimp only [Bind.bind,Option.bind]
      rw [expected]
      rfl

def run (h : Store) : List Action → Option Store
  | [] => some h
  | a :: rest => do run (← step h a) rest

inductive Runs : Store → List Action → Store → Prop where
  | nil : Runs h [] h
  | cons : Did h a t → Runs t rest u → Runs h (a::rest) u

theorem run_iff : run h actions = some t ↔ Runs h actions t := by
  induction actions generalizing h t with
  | nil =>
    constructor
    · intro eq; cases eq; exact .nil
    · intro ok; cases ok; rfl
  | cons a rest ih =>
    constructor
    · intro ok
      obtain ⟨_,one,more⟩ := Assign.bind_some_iff.mp ok
      exact .cons (step_iff.mp one) (ih.mp more)
    · intro ok
      cases ok with
      | cons one more => rw [run,step_iff.mpr one]; exact ih.mpr more

theorem Runs.unique (a : Runs h xs t) (b : Runs h xs u) : t = u :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

structure Program where
  family : Family
  actions : List Action
  deriving Repr, Lean.ToExpr

def approved (p : Program) := (run (initial p.family) p.actions).isSome

theorem approved_iff {p : Program} :
    approved p = true ↔ ∃ h, Runs (initial p.family) p.actions h := by
  constructor
  · intro ok
    cases seen : run (initial p.family) p.actions with
    | none => rw [approved,seen] at ok; contradiction
    | some _ => exact ⟨_,run_iff.mp seen⟩
  · rintro ⟨_,steps⟩
    rw [approved,run_iff.mpr steps]
    rfl

end JsProof.Test262.AdditionPrimitive
