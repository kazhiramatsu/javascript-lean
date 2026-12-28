import ObjectArgumentLaws
import Test262NumericText
import Test262RuntimeLex
import Test262Source

/-!
An ordinary Script realm restricted to length and integer-key reads.
The prototypes are the projections on these keys. The target, receiver,
getter objects, Test262Error prototype and global this have distinct
identities. Each throw constructs a fresh error and records the receiver.
No arbitrary unknown callback has a normal default result.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ApplyEffects
open Objects Objects.FunctionDispatch Objects.FunctionDispatch.Effects
open Objects.Assign (lengthKey indexKey)
open Values (Number Text)

abbrev V := Objects.Value

def num (n : Nat) : V := .primitive (.number (.ofNat n))

def units (s : String) := (bytes s).map Char.toNat

def own (k : String) : Objects.Key := .string (units k)

abbrev objectProto := 0
abbrev globalThis := 1
abbrev arrayProto := 2
abbrev functionProto := 3
abbrev numberProto := 4
abbrev booleanProto := 5
abbrev errorProto := 6
abbrev target := 7
abbrev throwing := 8
abbrev receiver := 9

structure Call where
  bound : V
  actual : List V
  deriving Repr, DecidableEq

structure State where
  count : Nat := 0
  calls : List Call := []
  getters : List (ObjectId × V) := []
  constants : List (ObjectId × Nat) := []
  result : Option ObjectId := none
  deriving Repr, DecidableEq

abbrev Store := Objects.Heap State

def plain (p : ObjectId) : Objects.Object := { prototype := some p }

def initial : Store :=
  let fn := plain functionProto
  { nodes := [{},plain objectProto,Arrays.build (some objectProto) 0 [],plain objectProto,plain objectProto,
              plain objectProto,plain objectProto,fn,fn,plain objectProto], extra := {} }

/- The only getter bodies in the source fragment are a throw and a
    constant return. The second form is installed on one object per call. -/
def captured (g : ObjectId) : List (ObjectId × Nat) → Option Nat
  | [] => none
  | (key,n)::xs => if g == key then some n else captured g xs

def getters : Calls State := fun id self args h =>
  let state := {h.extra with getters := h.extra.getters ++ [(id,self)]}
  let s := {h with extra := state}
  if !args.isEmpty then (.typeError,s)
  else if id = throwing then
    let (fresh,t) := s.allocate (plain errorProto)
    (.throwValue (.object fresh),t)
  else match captured id state.constants with
    | some n => (.normal (num n),s)
    | none => (.typeError,s)

def conversion : Strings.Ops State where
  codec := ⟨fun _ => none,fun _ => none,NumericText.toNumber⟩
  conversion := ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩
  toPrimitive := 0
  isRegExp _ _ := none

def ops : ArraySearch.Ops State := ordinary getters conversion

def active (_ : Store) (i : ObjectId) := i == target

def box : Assign.Boxing State :=
  Assign.freshBox (fun _ => some numberProto) (fun state _ _ => state)

inductive Body where
  | empty | bump | identity | report | rest
  deriving Repr, DecidableEq, Lean.ToExpr

def enter (strict : Bool) (h : Store) (self : V) := ArrayCallback.bindThis box globalThis strict h self

def note (h : Store) (bound : V) (args : List V) (bump : Bool) : Store :=
  let state := {h.extra with
    calls := h.extra.calls ++ [⟨bound,args⟩]
    count := h.extra.count + (if bump then 1 else 0)}
  {h with extra := state}

def leave (body : Body) (h : Store) (bound : V) (args : List V) : Outcome State V :=
  let s := note h bound args (body != .empty && body != .identity)
  match body with
  | .empty | .bump => (.normal .undef,s)
  | .identity => (.normal (.object receiver),s)
  | .rest =>
    let (fresh,t) := s.allocate (Arrays.build (some arrayProto) args.length (args.map some))
    (.normal (.object fresh),t)
  | .report =>
    let (id,u) := s.allocate (Arguments.visible objectProto args)
    let report := ((plain objectProto).put (own "thisArg") (.fresh bound)).put (own "args") (.fresh (.object id))
    let (fresh,t) := u.allocate report
    (.normal .undef,{t with extra := {t.extra with result := some fresh}})

def invoke (strict : Bool) (body : Body) : Invoke State := fun h id self args => do
  guard (id == target)
  let (bound,s) ← enter strict h self
  return leave body s bound args

def runList (method : Method) (strict : Bool) (body : Body) (h : Store)
    (self array : V) (fuel := 64) :=
  applyWith method active ops fuel (invoke strict body) h (.object target) self array

end JsProof.Test262.ApplyEffects
