import Test262DateDefaultRowsHost

/-! Both Date constructors have their own prototypes. A function written by the script still belongs to the home realm. Identities are local to a row, whose fresh instance cannot escape. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.DateDefaultRows
open Objects Objects.Dates
open Values (Number Datum Text)
open GeneratorMeta (V key num ascii)
open DatePeerCopy (Origin initial)
open Conversion (toStringKey valueOfKey)
open Conversion.Exotic (argument Converts)

structure Frame extends Host where
  book : Object := {}

def start (h : Frame) := initial.push h.book none

abbrev Store := World Unit

inductive Scalar where
  | natural (n : Nat)
  | text (s : Text)
  deriving Lean.ToExpr

def Scalar.datum : Scalar → Datum
  | .natural n => .number (.ofNat n)
  | .text s => .text s

inductive Change where
  | none
  | value (answer : Datum)
  | string (answer : Scalar)
  deriving Lean.ToExpr

def Change.output (h : Host) : Change → Datum
  | .string a => a.datum
  | _ => .text h.ds

def makeDate (h : Frame) (o : Origin) := FreshCopy.make (start h) o.proto instant
def fn := (DatePeerCopy.fn .home).put (key "prototype") (.data (.object 22) true false false)
def fnPrototype := ({prototype:=some Origin.home.obj} : Object).put
  (key "constructor") (.data (.object 21) true false true)
def added (h : Frame) (o : Origin) := ((makeDate h o).push fn none).push fnPrototype none
def instanceDate (o : Origin) : Object := {prototype:=some o.proto}
def patched (h : Frame) (o : Origin) (k : Key) :=
  let m := added h o
  {m with heap:=m.heap.setNode 20 ((instanceDate o).put k (.fresh (.object 21)))}

def localDate (h : Frame) (o : Origin) : Change → Store
  | .none => makeDate h o
  | .string _ => patched h o toStringKey
  | .value _ => patched h o valueOfKey

def Updated (h : Frame) (o : Origin) (k : Key) (m : Store) :=
  ∀ call, Set call (added h o).heap 20 k (.object 21) (.object 20) 2 (.normal true,m.heap)

structure Created (h : Frame) (o : Origin) (c : Change) : Prop where
  binding : DatePeerCopy.bound (start h) o
  constructed : Construct input instant
  fresh : (start h).heap.node 20 = none
  data : (makeDate h o).heap.node 20 = some (instanceDate o)
  slot : (localDate h o c).internal 20 = some instant
  update : match c with
    | .none => localDate h o c = makeDate h o
    | .value _ => Updated h o valueOfKey (localDate h o c)
    | .string _ => Updated h o toStringKey (localDate h o c)

theorem created (h : Frame) (o : Origin) (c : Change) : Created h o c := by
  have b : DatePeerCopy.bound (start h) o := by
    cases o <;> exact ⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩
  refine ⟨b,stamp.1,rfl,rfl,?_,?_⟩
  · cases c <;> rfl
  · cases c with
    | none => rfl
    | value | string => cases o <;> exact fun _ => set_iff.mpr rfl

theorem new_function (h : Frame) (o : Origin) :
    (makeDate h o).heap.node 21 = none ∧ (added h o).heap.node 21 = some fn ∧
    (added h o).heap.node 22 = some fnPrototype ∧ fn.prototype = some Origin.home.fn :=
  ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.DateDefaultRows
