import Test262TypedSetCoerceRead
import Test262TypedFillCoerceCast

/-!
The same two ordinary objects are retained for their references,
whereas nested arrays have fresh per-index identities. Record method
ids and receivers, including inherited Object.prototype.valueOf.
The array toString operation observes its ordinary length and own
element, for the three supported arrays only.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetCoerce
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout target targetId)
open KeyedTable.Read (Reader take text datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family binding same finish)
open TypedSetStore (Hooks State Memory)
open TypedArrays.Transfer (Context End Ops Runs)
open TypedSetStore (Concrete Representative image)
open TypedSetGate (isBig)
open TypedArrayIndex (Sample Prepared)

abbrev Trace := List (Nat × Nat)
abbrev Mem := Memory Trace

def Item.value (i : Nat) : Item → V
  | .scalar d => .primitive d
  | .first => .object 3
  | .second => .object 4
  | .array _ => .object (10+i)

def Item.child : Item → Object
  | .array none => Arrays.build (some 2) 0 []
  | .array (some b) => Arrays.build (some 2) 1 [some (num (if b then 1 else 0))]
  | _ => {}

def valueCells : Nat → List Item → Arrays.Slots
  | _,[] => []
  | i,x::xs => some (x.value i) :: valueCells (i+1) xs

def methods : Nat → List Item → Trace
  | _,[] => []
  | i,x::xs =>
    let rest := methods (i+1) xs
    match x with
    | .scalar _ => rest
    | .first => (8,3) :: rest
    | .second => (5,4) :: (9,4) :: rest
    | .array _ => (5,10+i) :: (7,10+i) :: rest

def root : Object :=
  (({} : Object).put Conversion.valueOfKey (.data (.object 5) true false true)).put
    Conversion.toStringKey (.data (.object 6) true false true)

def proto : Object :=
  ({prototype:=some 1} : Object).put Conversion.toStringKey (.data (.object 7) true false true)

def localObject (key : Key) (id : Nat) : Object :=
  ({prototype:=some 1} : Object).put key (.fresh (.object id))

def Program.source (p : Program) : Object :=
  Arrays.build (some 2) p.values.length (valueCells 0 p.values)

def Program.memory (p : Program) : Mem :=
  ⟨[p.source,root,proto,localObject Conversion.valueOfKey 8,
    localObject Conversion.toStringKey 9,{},{},{},{},{}] ++ p.values.map Item.child,{data:=[]}⟩

def tag (o : Object) : Option V := do
  let some (.data n ..) := o.own Assign.lengthKey | none
  if n = num 0 then return str ""
  guard (n = num 1)
  let some (.data x ..) := o.own (Assign.indexKey 0) | none
  if x = num 0 then return str "0"
  guard (x = num 1)
  return str "1"

theorem arrays : tag (Item.array none).child = some (str "") ∧
    tag (Item.array (some false)).child = some (str "0") ∧
    tag (Item.array (some true)).child = some (str "1") := ⟨rfl,rfl,rfl⟩

def Program.answer (p : Program) (h : Mem) (id : Nat) : Nat → Option V
  | 5 => some (.object id)
  | 7 => (h.node id).bind tag
  | 8 => if id = 3 then some (.primitive p.first) else none
  | 9 => if id = 4 then some (.primitive p.second) else none
  | _ => none

def Program.hooks (p : Program) : Hooks Trace where
  callable
   | .object n => decide (5 ≤ n ∧ n ≤ 9)
   | _ => false
  call fn self args h :=
    match self,args with
    | .object i,[] =>
      match p.answer h i fn with
      | some v => (.normal v,{h with extra:={h.extra with data:=(fn,i)::h.extra.data}})
      | none => (.typeError,h)
    | _,_ => (.typeError,h)

def Program.write (p : Program) (i : Nat) (d : Datum) (h : Mem) :
    Option (Outcome (State Trace) Unit) := do
  let .normal value ← TypedFillCoerce.cast p.kind d | none
  return TypedSetStore.commit i value h

def Program.put (p : Program) (h : Mem) (id i : Nat) (x : V) : Option (Outcome (State Trace) Unit) := do
  guard (id = targetId)
  Outcome.after (p.hooks.raw h x) (p.write i)

def Program.machine (p : Program) :=
  {TypedSetStore.ops p.kind p.values.length p.hooks with put:=p.put}

def context : Context := ⟨target,.object 0,.undef⟩
end JsProof.Test262.TypedSetCoerce
