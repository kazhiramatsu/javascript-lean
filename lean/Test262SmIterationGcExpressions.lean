import Test262SmIterationGcPlan
import ObjectArgumentsMap

/-!
Values sent to a generator are only made available at a suspension. Addition uses the exact decimal spelling of single digits for the string path, and NaN on the undefined path. A pending completion or captured argument cell remains in the suspended continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmIterationGc
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V Store key num str flag ascii unpack repack)
open GeneratorControl (Flow Trace drive Exit injected)
open YieldDelegate (Request)

def emit (v : V) (k : V → Body) : Body :=
  .pause v fun q => match q.method with
    | .next => k q.value
    | _ => .stop (injected q)

def sequence : List V → Body → Body
  | [],b => b
  | v::vs,b => emit v fun _ => sequence vs b

def invalid : Body := .perform .unsupported (fun _ => .stop .normal)
def halt : Body := .stop .normal

theorem interrupted (v : V) (k : V → Body) (e : Nat) :
    resume (.paused (fun q => match q.method with
      | .next => k q.value
      | _ => .stop (injected q))) (.raise e) = .stop (.thrown (.object e)) ∧
    Step (initial (emit v k)) (.next .undef) (.result v false)
      ⟨.paused (fun q => match q.method with
        | .next => k q.value
        | _ => .stop (injected q)),0⟩ := ⟨rfl,step_iff.mp rfl⟩

theorem collected (v : V) (rest : Body) (n : Nat) :
    Step ⟨.start (.perform .collect (fun _ => emit v (fun _ => rest))),n⟩
      (.next .undef) (.result v false)
      ⟨.paused (fun q => match q.method with
        | .next => rest
        | _ => .stop (injected q)),n+1⟩ := step_iff.mp rfl

def nan : V := .primitive (.number .nan)
def text (s : Text) : V := .primitive (.text s)

structure Expression where
  left : Nat
  middle : Nat
  right : Nat
  deriving Repr, Lean.ToExpr

-- Both outside operands are single decimal digits. The only normal
-- operands supplied to these yield expressions are undefined and text.
def surround (a b : Nat) (v : V) : Option V := do
  guard (a < 10 && b < 10)
  match v with
  | .primitive .undef => some nan
  | .primitive (.text s) => some (text ((48+a) :: (s ++ [48+b])))
  | _ => none

def combine (a b : V) : Option V :=
  match a,b with
  | .primitive .undef,.primitive .undef => some nan
  | .primitive (.text x),.primitive (.text y) => some (text (x++y))
  | _,_ => none

def operand (e : Expression) (k : V → Body) :=
  emit (num e.middle) fun v =>
    match surround e.left e.right v with
    | some w => k w
    | none => invalid

def pair (e : Expression) (k : V → Body) := operand e fun v => emit v k
def finishSum (v : V) (e : Expression) := pair e fun w =>
  match combine v w with
  | some sum => .stop (.returned sum)
  | none => invalid

def addBoth (a b : Expression) := pair a fun v => finishSum v b
def rewound (a b : Expression) :=
  (addBoth a b).protect (some (fun x => .stop (.thrown x))) halt

def handle (b : Expression) : V → Body
  | .object i => .stop (.thrown (.object i))
  | e => finishSum e b

def inCatch (a b : Expression) :=
  (pair a fun v => .stop (.thrown v)).protect (some (handle b)) halt

theorem rethrows (b : Expression) (i : ObjectId) :
    handle b (.object i) = .stop (.thrown (.object i)) := rfl

-- Preserve the pending completion until the finally clause resumes.
def cleanup (v : V) (pending : Exit) :=
  (Flow.yieldValue (χ:=Op) v).cleanup pending

theorem cleanup_normal (v x : V) (r : Exit) :
    cleanup v r = .pause v (fun q => .stop (r.overrideBy (injected q))) ∧
      r.overrideBy (injected ⟨.next,x⟩) = r := ⟨rfl,rfl⟩

theorem cleanup_replaced (v e : V) (r : Exit) :
    r.overrideBy (injected ⟨.raise,e⟩) = .thrown e ∧
    cleanup v r = .pause v (fun q => .stop (r.overrideBy (injected q))) := ⟨rfl,rfl⟩

-- Four distinct formal names. The materialized argument descriptor and
-- the local cell are consulted separately.
def parameter (strict : Bool) (args edits : List V) (i : Nat) : V :=
  let slot := Arguments.atIndex args i
  let localCell : Arguments.Binding := ⟨slot.getD .undef, !strict && slot.isSome⟩
  match Arguments.atIndex edits i with
  | none => localCell.value
  | some v => (localCell.sync (some (.fresh v))).value

def parameters (strict : Bool) (args edits : List V) :=
  [0,1,2,3].map (parameter strict args edits)

theorem strict_args (xs ys : List V) (i : Nat) :
    parameter true xs ys i = (Arguments.atIndex xs i).getD .undef := by
  unfold parameter
  cases Arguments.atIndex ys i <;> rfl

theorem mapped_args (actual : Arguments.atIndex args i = some a)
    (written : Arguments.atIndex edits i = some b) :
    parameter false args edits i = b ∧ parameter true args edits i = a := by
  unfold parameter
  rw [actual,written]
  exact ⟨rfl,rfl⟩

theorem absent_arg (actual : Arguments.atIndex args i = none) (strict edits) :
    parameter strict args edits i = .undef := by
  unfold parameter
  rw [actual]
  cases strict <;> cases Arguments.atIndex edits i <;> rfl

theorem index_reads (xs : List V) (n : Nat) (within : xs.length ≤ Arrays.maxLength)
    (seen : Arguments.atIndex xs n = some v) (idx : n < Arrays.maxLength) :
    (Arguments.visible 0 xs).own (Assign.indexKey n) = some (.fresh v) ∧
    (Arguments.visible 0 xs).own Assign.lengthKey = some (Arguments.size xs.length) :=
  ⟨(Arguments.initial_index _ _ _ within idx).trans (by rw [seen];rfl),Arguments.initial_length ..⟩

end JsProof.Test262.SmIterationGc
