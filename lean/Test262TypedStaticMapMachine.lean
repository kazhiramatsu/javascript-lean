import Test262TypedStaticMapSyntax

/-!
ECMA-262 2025 §§10.2.1.2, 10.4.4, 23.1.3.23 and 23.2.2.1.
Unmodified ordinary mapper functions may inspect their binding or the
received argument pair. The arguments length is read before any parameter
writes. The results array has no inherited indexed setter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticMap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat)
open TypedCtorProto.Read (ending)
open TypedArrays.Static (Context Ops Runs run End Compatible)
open TypedArrays.Species (number)
open TypedStaticValues (State Memory Source Batch mapId Supported allocated Views)
open TypedStaticGate (ordinary)
open TypedArrayStates (targetId target)
open Assign (lengthKey indexKey)
open Iteration.Indexed (read)

def globalId := mapId+1
def thisId := globalId+1
def resultId := thisId+1

def initial (p : Program) : Memory :=
  let h := TypedStaticValues.initial p.input
  {h with nodes:=h.nodes ++ [ordinary,ordinary,Arrays.build (some TypedStaticGate.Id.arrayProto) 0 []]}

def Receiver.value : Receiver → V
  | .global => .object globalId
  | .explicit => .object thisId
  | .missing => .undef

def Program.thisValue (p : Program) : V := if p.object then .object thisId else .undef

def Program.context (p : Program) : Context :=
  ⟨.object TypedStaticGate.Id.typed,.from (.object TypedStaticGate.Id.src)
    (.object mapId) p.thisValue TypedStaticGate.symbol⟩

def report (value index : V) (args : List V) :=
  ((ordinary.put (key "kValue") (.fresh value)).put (key "k") (.fresh index)).put
    (key "argsLength") (.fresh (number args.length))

def Body.capture (b : Body) (h : Memory) (self x k : V) (args : List V) : V × Memory :=
  match b with
  | .pair =>
    let (id,t) := h.allocate (report x k args)
    (.object id,t)
  | _ => (self,h)

def Answer.out (x : V) : Answer → V
  | .implicit => .undef
  | .bigZero => .primitive (.big 0)
  | .identity => x

def noBox : Assign.Boxing State := fun _ _ => none

def record (h : Memory) (bound : V) (args : List V) :=
  {h with extra:={h.extra with mapped:=h.extra.mapped ++ [(bound,args)]}}

def apply (p : Program) (strict : Bool) (h : Memory) (self : V)
    (args : List V) : Option (V × Memory) := do
  let [x,k] := args | none
  let (bound,t) ← ArrayCallback.bindThis noBox globalId strict h self
  let (v,w) := p.body.capture t bound x k args
  let u ← Iteration.Append.push w resultId [v]
  return (Answer.out x p.answer,record u bound args)

def call (p : Program) (strict : Bool) : Calls State := fun fn self args h =>
  if fn = mapId then
    match apply p strict h self args with
    | some (v,t) => (.normal v,t)
    | none => TypedStaticValues.unsupported h
  else TypedStaticValues.call p.base fn self args h

def ops (p : Program) (strict : Bool) (e : Element) : Ops State :=
  let o := TypedStaticValues.ops p.base e
  {o with hooks:={o.hooks with call:=call p strict}}

variable {p : Program} {s : Bool} {h t : Memory} {self v : V} {args : List V}

theorem compatible (ok : p.slots.length ≤ 4096) (a e : Element) :
    Compatible (ops p s a) (ops p s e) :=
  ⟨rfl,rfl,rfl,rfl,rfl,(TypedStaticValues.compatible (b:=p.base) ok a e).validates⟩

def Lookup (p : Program) (s : Bool) :=
  let h := initial p
  let i := TypedStaticGate.Id.typed
  Get (call p s) h i (key "from") (.object i) h.nodes.length
    (.normal (.object TypedStaticGate.Id.fromFn),h)

theorem lookup (p : Program) (s : Bool) : Lookup p s := get_iff.mpr rfl

theorem identities (p : Program) :
    (initial p).node globalId = some ordinary ∧ (initial p).node thisId = some ordinary ∧
    (initial p).node resultId = some (Arrays.build (some TypedStaticGate.Id.arrayProto) 0 []) ∧
    globalId ≠ thisId := ⟨rfl,rfl,rfl,by decide⟩

theorem binding (p : Program) (s : Bool) (h : Memory) :
    ArrayCallback.BindsThis noBox globalId h s p.thisValue
      (if p.object then .object thisId else if s then .undef else .object globalId) h := by
  unfold Program.thisValue
  cases p.object <;> cases s <;> exact ArrayCallback.bindThis_iff.mp rfl

theorem called (ok : call p s mapId self args h = (.normal v,t)) :
    apply p s h self args = some (v,t) := by
  rw [call,ite_eq_left rfl] at ok
  cases hit : apply p s h self args with
  | none => rw [hit] at ok;cases ok
  | some pair =>
    cases pair
    rw [hit] at ok
    cases ok
    rfl

theorem applied (ok : apply p s h self args = some (v,t)) :
    ∃ x k bound a item b c obj n, args = [x,k] ∧
      ArrayCallback.BindsThis noBox globalId h s self bound a ∧
      p.body.capture a bound x k args = (item,b) ∧
      b.node resultId = some obj ∧ Arrays.lengthOf obj = some (n,true) ∧
      n+1 ≤ Arrays.maxLength ∧
      Iteration.Append.Executes b (ArrayEnds.insert resultId n n [item]).script c ∧
      v = Answer.out x p.answer ∧ t = record c bound args := by
  cases args with
  | nil => cases ok
  | cons x tail =>
    cases tail with
    | nil => cases ok
    | cons k rest =>
      cases rest with
      | cons => cases ok
      | nil =>
        unfold apply at ok
        obtain ⟨⟨bound,a⟩,binding,ok⟩ := Assign.bind_some_iff.mp ok
        dsimp only at ok
        cases hit : p.body.capture a bound x k [x,k] with
        | mk item b =>
          rw [hit] at ok
          obtain ⟨c,pushed,last⟩ := Assign.bind_some_iff.mp ok
          cases last
          obtain ⟨obj,n,existsO,writable,small,events⟩ := Iteration.Append.plan pushed
          exact ⟨x,k,bound,a,item,b,c,obj,n,rfl,ArrayCallback.bindThis_iff.mp binding,
            hit,existsO,writable,small,events,rfl,rfl⟩
end JsProof.Test262.TypedStaticMap
