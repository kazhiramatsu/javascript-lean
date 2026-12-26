import Test262ConstructorSyntax
import Test262Methods

/-! Evaluation of the closed arguments and initializers in the constructor
profile. The cursor enumerates the explicit identities created by argument
expressions. Internal allocations of the engine are unobserved. The realm
has the ECMAScript 2025 intrinsics, the selected features and enough
resources for the fixed small allocations. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Constructors
open Values

inductive Actual where
  | datum (value : Datum)
  | object (id : Nat)
  | array (id : Nat) (elements : List Datum)
  | rawArray (rawId objectId : Nat)
  | closure (kind : Callback) (id : Nat)
  | globalFunction
  | symbol (id : Nat)
  | int32View (bufferId viewId : Nat)
  deriving Repr

-- Arguments are closed. Empty function literals are created, never called.
-- The one raw-array record and the four-byte shared view each use two
-- observable identities, in expression evaluation order.
def Argument.run (n : Nat) : Argument → Actual × Nat
  | .literal x => (.datum x.value,n)
  | .object => (.object n,n+1)
  | .array => (.array n [],n+1)
  | .one => (.array n [.number (Number.ofNat 1)],n+1)
  | .rawArray => (.rawArray (n+1) n,n+2)
  | .arrow => (.closure .arrow n,n+1)
  | .function => (.closure .function n,n+1)
  | .globalFunction => (.globalFunction,n)
  | .freshSymbol => (.symbol n,n+1)
  | .sharedView => (.int32View n (n+1),n+2)

inductive ArgumentStep (n : Nat) : Argument → Actual → Nat → Prop where
  | literal : ArgumentStep n (.literal x) (.datum x.value) n
  | object : ArgumentStep n .object (.object n) (n+1)
  | array : ArgumentStep n .array (.array n []) (n+1)
  | one : ArgumentStep n .one (.array n [.number (Number.ofNat 1)]) (n+1)
  | rawArray : ArgumentStep n .rawArray (.rawArray (n+1) n) (n+2)
  | arrow : ArgumentStep n .arrow (.closure .arrow n) (n+1)
  | function : ArgumentStep n .function (.closure .function n) (n+1)
  | globalFunction : ArgumentStep n .globalFunction .globalFunction n
  | symbol : ArgumentStep n .freshSymbol (.symbol n) (n+1)
  | sharedView : ArgumentStep n .sharedView (.int32View n (n+1)) (n+2)

inductive Arguments : Nat → List Argument → List Actual → Nat → Prop where
  | done : Arguments n [] [] n
  | more : ArgumentStep n x v k → Arguments k xs vs m → Arguments n (x :: xs) (v :: vs) m

def evaluate : Nat → List Argument → List Actual × Nat
  | n, [] => ([],n)
  | n, x :: xs =>
    let first := x.run n
    let rest := evaluate first.2 xs
    (first.1 :: rest.1,rest.2)

theorem Argument.step (x : Argument) (n : Nat) :
    ArgumentStep n x (x.run n).1 (x.run n).2 := by
  cases x <;> constructor

theorem evaluate_steps (n : Nat) (xs : List Argument) :
    Arguments n xs (evaluate n xs).1 (evaluate n xs).2 := by
  induction xs generalizing n with
  | nil => exact .done
  | cons x xs ih => exact .more (x.step n) (ih _)

theorem arguments_iff {n m : Nat} {xs : List Argument} {vs : List Actual} :
    Arguments n xs vs m ↔ evaluate n xs = (vs,m) := by
  constructor
  · intro steps
    induction steps with
    | done => rfl
    | more first _ ih =>
      rw [evaluate]
      cases first <;> simp only [Argument.run,ih]
  · intro eq
    have steps := evaluate_steps n xs
    rw [eq] at steps
    exact steps

theorem Arguments.deterministic {n m k : Nat} {xs : List Argument} {vs us : List Actual}
    (first : Arguments n xs vs m) (second : Arguments n xs us k) : vs = us ∧ m = k :=
  Prod.mk.inj ((arguments_iff.mp first).symm.trans (arguments_iff.mp second))

theorem Arguments.arity {n m : Nat} {xs : List Argument} {vs : List Actual}
    (steps : Arguments n xs vs m) : vs.length = xs.length := by
  induction steps with
  | done => rfl
  | more _ _ ih => exact congrArg Nat.succ ih

theorem Arguments.monotone {n m : Nat} {xs : List Argument} {vs : List Actual}
    (steps : Arguments n xs vs m) : n ≤ m := by
  induction steps with
  | done => exact Nat.le_refl _
  | more first _ ih =>
    refine Nat.le_trans ?_ ih
    cases first <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ 1 | exact Nat.le_add_right _ 2

-- A receiver initializer projects just the effects needed to identify
-- the prototype of a subsequent lookup. Time is an arbitrary input.
-- Buffer sizes, empty executors and the empty regexp are fixed by syntax.
inductive Origin where
  | prototype (root : String)
  | alias (member : Path)
  deriving Repr

inductive Preparation where
  | time (now : Number)
  | buffer (shared : Bool) (bytes : Nat)
  | instance (name : String)
  | executor
  | primitiveBigInt | freshSymbol
  | alias (member : Path)
  deriving Repr

inductive Initialized (now : Number) : Initializer → Origin → List Preparation → Prop where
  | dateNow : Initialized now .dateNow (.prototype "Date") [.time now,.instance "Date"]
  | view16 : Initialized now .view16 (.prototype "DataView") [.buffer false 16,.instance "DataView"]
  | map : Initialized now .map (.prototype "Map") [.instance "Map"]
  | set : Initialized now .set (.prototype "Set") [.instance "Set"]
  | weakMap : Initialized now .weakMap (.prototype "WeakMap") [.instance "WeakMap"]
  | weakSet : Initialized now .weakSet (.prototype "WeakSet") [.instance "WeakSet"]
  | pending : Initialized now .pendingPromise (.prototype "Promise") [.instance "Promise",.executor]
  | regexp : Initialized now .regexpEmpty (.prototype "RegExp") [.instance "RegExp"]
  | symbol : Initialized now .symbol (.prototype "Symbol") [.freshSymbol]
  | big : Initialized now .oneBigInt (.prototype "BigInt") [.primitiveBigInt]
  | weakReference : Initialized now .weakReference (.prototype "WeakRef") [.instance "WeakRef"]
  | registry : Initialized now .registry (.prototype "FinalizationRegistry")
      [.instance "FinalizationRegistry"]
  | buffer0 : Initialized now .buffer0 (.prototype "ArrayBuffer") [.buffer false 0]
  | buffer8 : Initialized now .buffer8 (.prototype "ArrayBuffer") [.buffer false 8]
  | shared1 : Initialized now .shared1 (.prototype "SharedArrayBuffer") [.buffer true 1]
  | shared8 : Initialized now .shared8 (.prototype "SharedArrayBuffer") [.buffer true 8]
  | alias : Initialized now (.alias p) (.alias p) [.alias p]

def Initializer.origin : Initializer → Origin
  | .dateNow => .prototype "Date"
  | .view16 => .prototype "DataView"
  | .map => .prototype "Map"
  | .set => .prototype "Set"
  | .weakMap => .prototype "WeakMap"
  | .weakSet => .prototype "WeakSet"
  | .pendingPromise => .prototype "Promise"
  | .regexpEmpty => .prototype "RegExp"
  | .symbol => .prototype "Symbol"
  | .oneBigInt => .prototype "BigInt"
  | .weakReference => .prototype "WeakRef"
  | .registry => .prototype "FinalizationRegistry"
  | .buffer0 | .buffer8 => .prototype "ArrayBuffer"
  | .shared1 | .shared8 => .prototype "SharedArrayBuffer"
  | .alias p => .alias p

theorem Initializer.prepares (x : Initializer) (now : Number) :
    ∃ trace, Initialized now x x.origin trace := by
  cases x <;> exact ⟨_,by constructor⟩

theorem Initialized.origin {now : Number} {x : Initializer} {origin : Origin} {trace}
    (done : Initialized now x origin trace) : x.origin = origin := by
  cases done <;> rfl

-- A primitive receiver also consults its corresponding prototype.
inductive Resolves (now : Number) : Option Binding → Path → List String → Prop where
  | direct : Resolves now none p p.names
  | inherited {b : Binding} :
    Initialized now b.init (.prototype root) trace →
    Resolves now (some b) ⟨b.name,[key]⟩ [root,"prototype",key]
  | alias {b : Binding} :
    Initialized now b.init (.alias source) trace →
    Resolves now (some b) ⟨b.name,[]⟩ source.names

def resolve (setup : Option Binding) (p : Path) : Option (List String) :=
  match setup with
  | none => some p.names
  | some b =>
    if p.root = b.name then
      match b.init.origin, p.rest with
      | .prototype owner, [key] => some [owner,"prototype",key]
      | .alias source, [] => some source.names
      | _, _ => none
    else none

theorem resolve_iff (now : Number) {setup : Option Binding} {p : Path} {names : List String} :
    resolve setup p = some names ↔ Resolves now setup p names := by
  constructor
  · intro eq
    cases setup with
    | none => cases eq; exact .direct
    | some b =>
      obtain ⟨root,tail⟩ := p
      simp only [resolve] at eq
      split at eq
      next same =>
        subst root
        obtain ⟨trace,done⟩ := b.init.prepares now
        cases origin : b.init.origin with
        | prototype owner =>
          rw [origin] at eq done
          cases tail with
          | nil => cases eq
          | cons key rest =>
            cases rest <;> cases eq
            exact .inherited done
        | alias source =>
          rw [origin] at eq done
          cases tail <;> cases eq
          exact .alias done
      · cases eq
  · intro path
    cases path with
    | direct => rfl
    | inherited done => simp only [resolve,ite_true,done.origin]
    | alias done => simp only [resolve,ite_true,done.origin]

end JsProof.Test262.Constructors
