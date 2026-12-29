import Test262TypedInputBigRead

/-!
Initializers take dense, wrapped or array-like input. ToBigInt performs
the string grammar check separately from the element's width conversion.
A new SyntaxError object is distinguishable from a TypeError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputBig
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Frame Phase End)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open Assign (lengthKey indexKey)
open TypedStaticGate (iteratorKey ordinary errorObject)
open TypedStaticGate.Id (typed customProto src iter getter record openIt next)
open TypedInput (request)
open ByteConversions (Column)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize lane)
open TypedInputCells (State Memory Event Place Stored Raised raised compatible ops base emit
  exception unsupported member caught stored)
open TypedInputHooks (Stage route)
open TypedSetBigInt (Command Answer)
open TypedSetGate.Read (literal)
open TypedSetBigInt.Read (tests value power nextLine)

abbrev Carrier := TypedInputHooks.Shape

def data (xs : List V) :=
  Arrays.build (some TypedStaticGate.Id.arrayProto) xs.length (xs.map some)

def arg (xs : List V) : Carrier → Object
  | .array => data xs
  | .like => {prototype:=some 0, properties:=(lengthKey,.fresh (num xs.length)) :: Arrays.cells 0 (xs.map some)}
  | .iterable => ordinary.put iteratorKey (.fresh (.object openIt))

def initial (xs : List V) (s : Carrier) : Memory :=
  (base (arg xs s)).setNode TypedStaticGate.Id.list (data xs)

def syntaxObject : Object := {prototype:=some TypedStaticGate.Id.errorProto}

def thrown (h : Memory) : Outcome State Unit :=
  let (id,t) := h.allocate syntaxObject
  (.throwValue (.object id),{t with extra:={h.extra with error:=some id}})

def put (h : Memory) (dst i : Nat) (v : V) : Option (Outcome State Unit) := do
  let p ← h.extra.place
  guard (p.target = dst ∧ i = h.extra.raw.length ∧ i < p.count)
  match ← BigIntConversion.toBigInt v with
  | .value z => return (.normal (),{h with extra:={h.extra with raw:=h.extra.raw ++ [.big z]}})
  | .syntaxError => return thrown h
  | .typeError => return (.typeError,h)
  | _ => none

def machine (s : Carrier) :=
  {ops true (TypedInputHooks.call .direct s) with put}

theorem simulation (s : Carrier) (e f : Element) : Compatible (machine s) e f :=
  fun _ _ _ => rfl

theorem converts {h : Memory} {i dst : Nat} {v : V} {out : Outcome State Unit}
    (ok : put h dst i v = some out) :
    ∃ p, h.extra.place = some p ∧ p.target = dst ∧ i = h.extra.raw.length ∧ i < p.count ∧
      ((BigIntConversion.Converted v .syntaxError ∧ out = thrown h) ∨
       (BigIntConversion.Converted v .typeError ∧ out = (.typeError,h)) ∨
       ∃ z, BigIntConversion.Converted v (.value z) ∧
         out = (.normal (),{h with extra:={h.extra with raw:=h.extra.raw ++ [.big z]}})) := by
  obtain ⟨p,here,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,ready,ok⟩ := Assign.bind_some_iff.mp ok
  unfold guard at ready
  split at ready
  · rename_i valid
    obtain ⟨conversion,ran,ok⟩ := Assign.bind_some_iff.mp ok
    have witness := BigIntConversion.conversion_iff.mp ran
    refine ⟨p,here,valid.1,valid.2.1,valid.2.2,?_⟩
    cases conversion with
    | syntaxError => cases ok;exact .inl ⟨witness,rfl⟩
    | typeError => cases ok;exact .inr (.inl ⟨witness,rfl⟩)
    | value z => cases ok;exact .inr (.inr ⟨z,witness,rfl⟩)
    | _ => cases ok
  · cases ready

def location (xs : List V) (s : Carrier) : Place :=
  let id := (initial xs s).nodes.length
  ⟨id,id+1+(if s = .like then 0 else xs.length+1),xs.length⟩

def events (n : Nat) (s : Carrier) : List Event :=
  if s = .like then [] else .openIt :: List.replicate (n+1) .advance

def exec (xs : List V) (s : Carrier) :=
  evaluate (machine s) .bigInt64 request (8*xs.length+12) (initial xs s)

abbrev Prepared (xs : List V) (s : Carrier) (out : End State) :=
  xs.length ≤ 10 ∧ out.heap.extra.place = some (location xs s) ∧
  out.heap.extra.log = events xs.length s ∧ out.heap.extra.bad = false

def accepts (xs : List V) (s : Carrier) (out : End State) : Answer → Bool
  | .values _ => decide (out.phase = .result ∧ out.status = .normal (.object (location xs s).target) ∧
      out.heap.extra.raw.length = xs.length ∧ out.heap.extra.error = none)
  | .typeError => decide (out.phase = .put ∧ out.status = .typeError ∧
      out.heap.extra.raw = [] ∧ out.heap.extra.error = none)
  | .syntaxError =>
    match out.heap.extra.error with
    | some id => decide (out.phase = .put ∧ out.heap.extra.raw = [] ∧
        out.status = .throwValue (.object id) ∧ out.heap.node id = some syntaxObject)
    | none => false

def decoded (e : Element) (raw : Column) : Answer → Bool
  | .values want => TypedColumn.ready true raw e && decide (normalize e raw = some want)
  | _ => true

def probe (s : Carrier) (xs : List V) (ans : Answer) (members : List Element) : Bool :=
  match exec xs s with
  | none => false
  | some out => decide (Prepared xs s out) && accepts xs s out ans &&
    members.all fun e => decoded e out.heap.extra.raw ans
end JsProof.Test262.TypedInputBig
