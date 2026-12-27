import Test262PromiseLiftLaw

/-!
Executable observations read the call record, ordinary prototype chain, result and generated function metadata. A failed call has to be consumed explicitly by assert.throws. In particular, a boolean check on a side effect alone can never mask a thrown completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift
open Objects (ObjectId)
open Values (Text)

structure Frame where
  fn : ObjectId
  receiver : Val
  args : List Val
  deriving Repr

def frames (constructing : Bool) : List Event → List Frame
  | [] => []
  | .create id r args :: more =>
    if constructing then ⟨id,.object r,args⟩ :: frames constructing more
    else frames constructing more
  | .invoke id r args :: more =>
    if constructing then frames constructing more
    else ⟨id,r,args⟩ :: frames constructing more
  | _ :: more => frames constructing more

def Frame.read (fr : Frame) (reject : Bool) := if reject then second fr.args else first fr.args

def generatedOf (fr : Frame) (reject : Bool) : Option AsyncPromiseFinally.Generated := do
  let .object id := fr.read reject | none
  functionOf id

def isFunction (v : Val) (expect : Text) := callable v && expect == chars "function"

def Check.frame (fr : Frame) (base : Target) : Check → Bool
  | .receiver => fr.receiver == base.value
  | .count n => fr.args.length == n
  | .argument b v => fr.read b == v
  | .wrapperType b expected => isFunction (fr.read b) expected
  | .distinct b => fr.read b != .object original
  | .length b n => (generatedOf fr b).any (fun fn => fn.arity == n)
  | .display b s => (generatedOf fr b).any (fun fn => fn.name == s)
  | .isConstructor b expected =>
    (generatedOf fr b).any (fun fn => AsyncPromiseFinally.helper fn == expected)
  | .construct b e =>
    (generatedOf fr b).any (fun fn => e == .typeError &&
      AsyncPromiseFinally.construct (.generated fn) (.generated fn) == .typeError)
  | .constructorType expected => isFunction (first fr.args) expected
  | .constructorArity n =>
    -- A GetCapabilitiesExecutor takes two formal parameters.
    first fr.args == .object executor && n == 2
  | _ => false

def ancestor (h : Heap) (parent : ObjectId) : Nat → ObjectId → Bool
  | 0,_ => false
  | fuel+1,id =>
    match h.node id with
    | some {prototype := some up,..} => up == parent || ancestor h parent fuel up
    | _ => false

def instanceOf (v : Val) (ctor : ObjectId) (h : Heap) : Bool :=
  match v with
  | .object id =>
    if ctor == native then ancestor h proto 4 id
    else if ctor == subclass then ancestor h derivedProto 4 id
    else false
  | _ => false

def normal (out : End) : Option Val :=
  match out.1 with
  | .normal v => some v
  | _ => none

def failure (out : End) : Option ErrorClass :=
  match out.1 with
  | .typeError => some .typeError
  | .throwValue (.object id) => if id == errorId then some .testError else none
  | _ => none

def Check.raisesError : Check → Bool
  | .raises _ => true
  | _ => false

def Check.helper : Check → Bool
  | .isConstructor .. => true
  | _ => false

def methodFunction : Method → Bool
  | .recover | .cleanup | .chain => true
  | _ => false

def Trial.frames (p : Trial) (out : End) :=
  PromiseLift.frames (p.method == .chain) out.2.extra.trace

def Check.holds (p : Trial) (out : End) (c : Check) : Bool :=
  let fs := p.frames out
  match c with
  | .typeName expected => methodFunction p.method && expected == chars "function"
  | .raises err => failure out == some err
  | .called n => fs.length == n
  | .returned => normal out == some (.object payload)
  | .marked bit => fs.any (fun fr => fr.fn == voidHook) == bit
  | .resultOf id => (normal out).any (fun v => instanceOf v id out.2)
  | .thisOf id => fs.head?.any (fun fr => instanceOf fr.receiver id out.2)
  | .speciesThis => normal out == some p.base.value
  | _ => fs.head?.any (fun fr => c.frame fr p.base)

def Trial.helper (p : Trial) := p.tests.any Check.helper

def Trial.checked (p : Trial) (out : End) :=
  !p.tests.isEmpty &&
    (if p.tests.any Check.raisesError then (failure out).isSome else (normal out).isSome) &&
    p.tests.all (Check.holds p out) &&
    out.2.extra.ledger.queue.isEmpty && out.2.extra.ledger.unhandled.isEmpty

def File.helper (f : File) := f.trials.any Trial.helper

theorem wrapper_check (base : Target) (b : Bool) :
    let fr : Frame := ⟨watch,base.value,[wrapper false,wrapper true]⟩
    (Check.wrapperType b (chars "function")).frame fr base = true ∧
    (Check.distinct b).frame fr base = true ∧
    (Check.length b 1).frame fr base = true ∧
    (Check.display b []).frame fr base = true ∧
    (Check.isConstructor b false).frame fr base = true ∧
    (Check.construct b .typeError).frame fr base = true := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.PromiseLift
